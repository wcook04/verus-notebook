// RustCrypto's SHA-2 padding, from block-buffer 0.12.0 (MIT or Apache-2.0), under contracts written as named clauses.
// Written by padding_build.py. The three function bodies are copied from the published crate. Nobody retyped them.
// The contracts follow FIPS 180-4 section 5.1.1. build.py joins this file with the compression proof into sha256.rs.
#![recursion_limit = "1024"]
use vstd::prelude::*;

// property!: a Verus contract written as named clauses, read top to bottom like a proptest.
//
//     property! {
//         /// What the function is for.
//         impl BlockBuffer
//         pub fn name(&mut self, n: u64, sink: &mut impl Sink, ghost count: int) -> (out: u8)
//
//         on entry {
//             "key: sentence" => [let name = expression using self, sink and the parameters],
//         }
//         on return {
//             "key: sentence" => [let name = expression using self, sink, out and the names above],
//         }
//         requires {
//             "key: sentence" => [expression],
//         }
//         ensures {
//             "key: sentence" => [expression],
//         }
//         implementation { the function body }
//     }
//
// In a name, `self` and every `&mut` parameter mean their value on entry (first section)
// or on return (second section). For `x: &mut T`, on entry is `old(x)`, on return is `final(x)`.
// `ghost n: T` becomes Verus's `Ghost(n): Ghost<T>`. Clauses in `requires` and `ensures` use the names
// and the parameters; they do not use `self` directly.
//
// Each clause becomes its own `requires` or `ensures` obligation carrying its label as a proof note,
// so Verus names the clause that fails. The macro also writes a module with the function's name:
//
//     mod name {
//         spec fn precondition(self at the start, each &mut parameter at the start, the other parameters) -> bool
//         spec fn postcondition((self at the start, self at the end), the parameters in order, with each
//                            &mut one as (start, end), then the return value) -> bool
//     }
//
// Each is its section's clauses joined with `&&`, so a proof can state the whole contract over any
// values. The function's contract and the module come from the same tokens, so they cannot drift apart.
//
// The `impl Type` line is left out for a free function. `self` may be `&mut self` or `&self`. The type
// after `impl` is one name, without generic arguments. A parameter written `mut n: T` is a mutable local
// copy, as in Rust; the clauses see the value it was called with.
// build.py --check checks that each let label names its binding and that each key occurs once per contract.
//
// The crate needs `#![recursion_limit = "1024"]`: the macro reads names one token at a time.
#[allow(unused_macros)]
macro_rules! property {
    // ---- Entry: read the header, then the parameters. -------------------------------------
    (
        $(#[$attr:meta])*
        impl $ty:ident
        pub fn $($rest:tt)*
    ) => { property! { @header [$(#[$attr])*] [$ty] [pub] fn $($rest)* } };
    (
        $(#[$attr:meta])*
        impl $ty:ident
        fn $($rest:tt)*
    ) => { property! { @header [$(#[$attr])*] [$ty] [] fn $($rest)* } };
    (
        $(#[$attr:meta])*
        pub fn $($rest:tt)*
    ) => { property! { @header [$(#[$attr])*] [] [pub] fn $($rest)* } };
    (
        $(#[$attr:meta])*
        fn $($rest:tt)*
    ) => { property! { @header [$(#[$attr])*] [] [] fn $($rest)* } };

    (@header $attrs:tt $ty:tt $vis:tt
        fn $name:ident ( $($params:tt)* ) $(-> ($ret:ident : $rty:ty))?
        $(on entry { $($start:tt)* })?
        $(on return { $($end:tt)* })?
        $(requires { $($given:tt)* })?
        ensures { $($guar:tt)* }
        implementation $body:tt
    ) => {
        property! { @params
            // context: attributes, type, visibility, name, return, body, the four sections, and the
            // one identifier the macro introduces (written here once, so every copy is the same variable).
            {$attrs $ty $vis [$name] [$(-> ($ret : $rty))?] [$($ret : $rty)?] $body
             [$($($start)*)?] [$($($end)*)?] [$($($given)*)?] [$($guar)*] [receiver]}
            // the seven lists read below, empty
            [] [] [] [] [] [] []
            $($params)*
        }
    };

    // ---- Parameters. ----------------------------------------------------------------------
    // Seven lists grow here: the signature, the parameters of `requires`, the parameters of
    // `ensures`, the bindings in front of a `requires` clause, in front of an `ensures` clause,
    // in front of the body of `requires`, and the names of the `&mut` parameters.
    // &mut self
    (@params {$a:tt [$ty:ident] $v:tt $n:tt $r:tt $rp:tt $b:tt $s:tt $e:tt $g:tt $q:tt [$recv:ident]}
        [$($sig:tt)*] [$($gp:tt)*] [$($ep:tt)*] [$($sb:tt)*] [$($eb:tt)*] [$($mb:tt)*] $muts:tt
        & mut $self_:tt $(, $($rest:tt)*)?
    ) => { property! { @params {$a [$ty] $v $n $r $rp $b $s $e $g $q [$recv]}
        [$($sig)* & mut $self_,] [$($gp)* $recv: $ty,] [$($ep)* $recv: ($ty, $ty),]
        [$($sb)* let $recv = (*old($self_), *old($self_));]
        [$($eb)* let $recv = (*old($self_), *final($self_));]
        [$($mb)* let $recv = ($recv, $recv);]
        $muts $($($rest)*)? } };
    // &self
    (@params {$a:tt [$ty:ident] $v:tt $n:tt $r:tt $rp:tt $b:tt $s:tt $e:tt $g:tt $q:tt [$recv:ident]}
        [$($sig:tt)*] [$($gp:tt)*] [$($ep:tt)*] [$($sb:tt)*] [$($eb:tt)*] [$($mb:tt)*] $muts:tt
        & $self_:tt $(, $($rest:tt)*)?
    ) => { property! { @params {$a [$ty] $v $n $r $rp $b $s $e $g $q [$recv]}
        [$($sig)* & $self_,] [$($gp)* $recv: $ty,] [$($ep)* $recv: ($ty, $ty),]
        [$($sb)* let $recv = (*$self_, *$self_);]
        [$($eb)* let $recv = (*$self_, *$self_);]
        [$($mb)* let $recv = ($recv, $recv);]
        $muts $($($rest)*)? } };
    // mut name: T
    (@params $c:tt [$($sig:tt)*] [$($gp:tt)*] [$($ep:tt)*] $sb:tt $eb:tt $mb:tt $muts:tt
        mut $p:ident : $t:ty $(, $($rest:tt)*)?
    ) => { property! { @params $c
        [$($sig)* mut $p: $t,] [$($gp)* $p: $t,] [$($ep)* $p: $t,] $sb $eb $mb $muts $($($rest)*)? } };
    // ghost name: T
    (@params $c:tt [$($sig:tt)*] [$($gp:tt)*] [$($ep:tt)*] $sb:tt $eb:tt $mb:tt $muts:tt
        ghost $p:ident : $t:ty $(, $($rest:tt)*)?
    ) => { property! { @params $c
        [$($sig)* Ghost($p): Ghost<$t>,] [$($gp)* $p: $t,] [$($ep)* $p: $t,] $sb $eb $mb $muts
        $($($rest)*)? } };
    // name: &mut T
    (@params $c:tt [$($sig:tt)*] [$($gp:tt)*] [$($ep:tt)*] [$($sb:tt)*] [$($eb:tt)*] [$($mb:tt)*]
        [$($m:ident)*] $p:ident : & mut $t:ty $(, $($rest:tt)*)?
    ) => { property! { @params $c
        [$($sig)* $p: &mut $t,] [$($gp)* $p: $t,] [$($ep)* $p: ($t, $t),]
        [$($sb)* let $p = (*old($p), *old($p));]
        [$($eb)* let $p = (*old($p), *final($p));]
        [$($mb)* let $p = ($p, $p);]
        [$($m)* $p] $($($rest)*)? } };
    // name: T
    (@params $c:tt [$($sig:tt)*] [$($gp:tt)*] [$($ep:tt)*] $sb:tt $eb:tt $mb:tt $muts:tt
        $p:ident : $t:ty $(, $($rest:tt)*)?
    ) => { property! { @params $c
        [$($sig)* $p: $t,] [$($gp)* $p: $t,] [$($ep)* $p: $t,] $sb $eb $mb $muts $($($rest)*)? } };
    // done: read the names that hold on entry
    (@params {$a:tt $ty:tt $v:tt $n:tt $r:tt [$($rp:tt)*] $b:tt [$($s:tt)*] $e:tt $g:tt $q:tt [$recv:ident]}
        $sig:tt $gp:tt [$($ep:tt)*] $sb:tt $eb:tt $mb:tt $muts:tt
    ) => { property! { @names 0 {$a $ty $v $n $r [$($rp)*] $b [] $e $g $q [$recv]}
        $sig $gp [$($ep)* $($rp)*] [$sb $eb $mb] $muts [] $($s)* } };

    // ---- Names. Each becomes `let name = { let p = p.0; expression with self as receiver.0 };` --
    // (.0 on entry, .1 on return)
    (@names $i:tt $c:tt $sig:tt $gp:tt $ep:tt $binds:tt $muts:tt $lets:tt
        $label:tt => [let $name:ident = $($x:tt)+] $(, $($rest:tt)*)?
    ) => { property! { @rewrite $i $c
        [@named $i $c $sig $gp $ep $binds $muts $lets $name [$($($rest)*)?]] [] [] $($x)+ } };
    (@named $i:tt $c:tt $sig:tt $gp:tt $ep:tt $binds:tt [$($m:ident)*] [$($lets:tt)*] $name:ident
        [$($rest:tt)*] { $($x:tt)* }
    ) => { property! { @names $i $c $sig $gp $ep $binds [$($m)*]
        [$($lets)* let $name = { $(let $m = $m.$i;)* $($x)* };] $($rest)* } };
    // names at the start done: keep them, then read the names at the end
    (@names 0 {$a:tt $ty:tt $v:tt $n:tt $r:tt $rp:tt $b:tt [] [$($e:tt)*] $g:tt $q:tt $recv:tt}
        $sig:tt $gp:tt $ep:tt $binds:tt $muts:tt $lets:tt
    ) => { property! { @names 1 {$a $ty $v $n $r $rp $b $lets [] $g $q $recv}
        $sig $gp $ep $binds $muts [] $($e)* } };
    // names at the end done: build the clauses
    (@names 1 {$a:tt $ty:tt $v:tt $n:tt $r:tt $rp:tt $b:tt [$($sl:tt)*] [] [$($g:tt)*] [$($q:tt)*] $recv:tt}
        $sig:tt $gp:tt $ep:tt [[$($sb:tt)*] [$($eb:tt)*] [$($mb:tt)*]] $muts:tt [$($el:tt)*]
    ) => { property! { @clauses
        {$a $ty $v $n $r $b $recv $sig $gp $ep [$($mb)* $($sl)*] [$($sl)* $($el)*] [$($g)*] [$($q)*]}
        [$($sb)* $($sl)*] [] [$($g)*] [$($eb)* $($sl)* $($el)*] [] [$($q)*] } };

    // ---- Rewrite `self` to receiver.0 or receiver.1, looking inside brackets. ----------------
    (@rewrite $i:tt $c:tt [$($k:tt)*] [] [$($out:tt)*]) => { property! { $($k)* { $($out)* } } };
    (@rewrite $i:tt $c:tt $k:tt [[$($o:tt)*] paren [$($r:tt)*] $($st:tt)*] [$($out:tt)*]) => {
        property! { @rewrite $i $c $k [$($st)*] [$($o)* ( $($out)* )] $($r)* } };
    (@rewrite $i:tt $c:tt $k:tt [[$($o:tt)*] bracket [$($r:tt)*] $($st:tt)*] [$($out:tt)*]) => {
        property! { @rewrite $i $c $k [$($st)*] [$($o)* [ $($out)* ]] $($r)* } };
    (@rewrite $i:tt $c:tt $k:tt [[$($o:tt)*] brace [$($r:tt)*] $($st:tt)*] [$($out:tt)*]) => {
        property! { @rewrite $i $c $k [$($st)*] [$($o)* { $($out)* }] $($r)* } };
    (@rewrite $i:tt {$a:tt $ty:tt $v:tt $n:tt $r:tt $rp:tt $b:tt $s:tt $e:tt $g:tt $q:tt [$recv:ident]}
        $k:tt $st:tt [$($out:tt)*] self $($rest:tt)*
    ) => { property! { @rewrite $i {$a $ty $v $n $r $rp $b $s $e $g $q [$recv]}
        $k $st [$($out)* $recv.$i] $($rest)* } };
    (@rewrite $i:tt $c:tt $k:tt [$($st:tt)*] [$($out:tt)*] ( $($in:tt)* ) $($rest:tt)*) => {
        property! { @rewrite $i $c $k [[$($out)*] paren [$($rest)*] $($st)*] [] $($in)* } };
    (@rewrite $i:tt $c:tt $k:tt [$($st:tt)*] [$($out:tt)*] [ $($in:tt)* ] $($rest:tt)*) => {
        property! { @rewrite $i $c $k [[$($out)*] bracket [$($rest)*] $($st)*] [] $($in)* } };
    (@rewrite $i:tt $c:tt $k:tt [$($st:tt)*] [$($out:tt)*] { $($in:tt)* } $($rest:tt)*) => {
        property! { @rewrite $i $c $k [[$($out)*] brace [$($rest)*] $($st)*] [] $($in)* } };
    (@rewrite $i:tt $c:tt $k:tt $st:tt [$($out:tt)*] $t:tt $($rest:tt)*) => {
        property! { @rewrite $i $c $k $st [$($out)* $t] $($rest)* } };

    // ---- Clauses: each one is its own obligation, with the names bound in front of it. -------
    (@clauses $c:tt [$($sl:tt)*] [$($req:tt)*] [$label:tt => [$($x:tt)+] $(, $($rest:tt)*)?]
        $el:tt $ens:tt $q:tt
    ) => { property! { @clauses $c [$($sl)*]
        [$($req)* #![verifier::proof_note($label)] ({ $($sl)* $($x)+ }),] [$($($rest)*)?] $el $ens $q } };
    (@clauses $c:tt $sl:tt $req:tt [] [$($el:tt)*] [$($ens:tt)*]
        [$label:tt => [$($x:tt)+] $(, $($rest:tt)*)?]
    ) => { property! { @clauses $c $sl $req [] [$($el)*]
        [$($ens)* #![verifier::proof_note($label)] ({ $($el)* $($x)+ }),] [$($($rest)*)?] } };

    // ---- Emit the function and its module. ---------------------------------------------------
    (@clauses $c:tt $sl:tt [] [] $el:tt [$($ens:tt)*] []) => { property! { @emit $c [] [ensures $($ens)*] } };
    (@clauses $c:tt $sl:tt [$($req:tt)+] [] $el:tt [$($ens:tt)*] []) => {
        property! { @emit $c [requires $($req)+] [ensures $($ens)*] } };
    (@emit {[$($attr:tt)*] [$ty:ident] [$($vis:tt)*] [$name:ident] [$($ret:tt)*] $body:tt [$recv:ident]
            [$($sig:tt)*] [$($gp:tt)*] [$($ep:tt)*] [$($gl:tt)*] [$($el:tt)*]
            [$($gk:tt => [$($gx:tt)+]),* $(,)?] [$($qk:tt => [$($qx:tt)+]),* $(,)?]}
        [$($req:tt)*] [$($ens:tt)*]
    ) => {
        verus! {
            impl $ty {
                $($attr)*
                $($vis)* fn $name($($sig)*) $($ret)*
                    $($req)*
                    $($ens)*
                $body
            }

            /// The clauses of the function with this name, joined with `&&`.
            #[allow(unused_variables)]
            pub mod $name {
                use super::*;

                /// The conjunction of the requires clauses, over the entry values.
                pub(crate) open spec fn precondition($($gp)*) -> bool {
                    $($gl)*
                    true $(&& ($($gx)+))*
                }

                /// The conjunction of the ensures clauses, over the entry and return values.
                pub(crate) open spec fn postcondition($($ep)*) -> bool {
                    $($el)*
                    true $(&& ($($qx)+))*
                }
            }
        }
    };
    (@emit {[$($attr:tt)*] [] [$($vis:tt)*] [$name:ident] [$($ret:tt)*] $body:tt [$recv:ident]
            [$($sig:tt)*] [$($gp:tt)*] [$($ep:tt)*] [$($gl:tt)*] [$($el:tt)*]
            [$($gk:tt => [$($gx:tt)+]),* $(,)?] [$($qk:tt => [$($qx:tt)+]),* $(,)?]}
        [$($req:tt)*] [$($ens:tt)*]
    ) => {
        verus! {
            $($attr)*
            $($vis)* fn $name($($sig)*) $($ret)*
                $($req)*
                $($ens)*
            $body

            /// The clauses of the function with this name, joined with `&&`.
            #[allow(unused_variables)]
            pub mod $name {
                use super::*;

                /// The conjunction of the requires clauses, over the entry values.
                pub(crate) open spec fn precondition($($gp)*) -> bool {
                    $($gl)*
                    true $(&& ($($gx)+))*
                }

                /// The conjunction of the ensures clauses, over the entry and return values.
                pub(crate) open spec fn postcondition($($ep)*) -> bool {
                    $($el)*
                    true $(&& ($($qx)+))*
                }
            }
        }
    };
}

verus! {

/// ℓ, the message length in bits (section 5.1.1): 512 for each message block already processed plus 8 for each
/// buffered byte.
pub open spec fn message_bits(earlier_blocks: int, tail_bytes: int) -> int {
    512 * earlier_blocks + 8 * tail_bytes
}

/// `spec fn` in the trusted closure of `u64::to_be_bytes`. Section 5.1.1: "the 64-bit block that is equal to the
/// number ℓ", as 8 bytes in the big-endian convention. n is reduced modulo 2^64.
#[verus::trusted(spec)]
pub open spec fn big_endian(n: int) -> Seq<u8> {
    seq![
        ((n / 0x0100_0000_0000_0000int) % 256) as u8,
        ((n / 0x0001_0000_0000_0000int) % 256) as u8,
        ((n / 0x0000_0100_0000_0000int) % 256) as u8,
        ((n / 0x0000_0001_0000_0000int) % 256) as u8,
        ((n / 0x0000_0000_0100_0000int) % 256) as u8,
        ((n / 0x0000_0000_0001_0000int) % 256) as u8,
        ((n / 0x0000_0000_0000_0100int) % 256) as u8,
        (n % 256) as u8,
    ]
}

/// Section 5.1.1 for a message of whole bytes: `tail`, the byte 0x80, `fewest_zeros` zero bytes, then `bits` as a
/// 64-bit block. `tail` is the message or its final incomplete block, and `bits` is ℓ.
pub open spec fn fips_padded(tail: Seq<u8>, bits: int) -> Seq<u8> {
    tail + seq![0x80u8] + zeros(fewest_zeros(tail.len() as int)) + big_endian(bits)
}

/// Section 5.1.1 in bytes: `(64 - (tail_bytes + 1 + 8) % 64) % 64`, the number z of zero bytes after 0x80. Lemma
/// `fewest_zeros_is_least` states that z is the least non-negative solution of `tail_bytes + 1 + z + 8 ≡ 0 (mod 64)`.
pub open spec fn fewest_zeros(tail_bytes: int) -> int {
    (64 - (tail_bytes + 1 + 8) % 64) % 64
}

/// For n >= 0, n bytes, each 0x00.
pub open spec fn zeros(n: int) -> Seq<u8> {
    Seq::new(n as nat, |i: int| 0u8)
}

/// The concatenation of a sequence of byte sequences, in order.
pub open spec fn joined(blocks: Seq<Seq<u8>>) -> Seq<u8>
    decreases blocks.len(),
{
    if blocks.len() == 0 { Seq::empty() } else { joined(blocks.drop_last()) + blocks.last() }
}

/// The elements of `after` from index `before.len()` onwards. When `before` is a prefix of `after`, these are the
/// elements appended since `before`.
pub open spec fn new_blocks(before: Seq<Seq<u8>>, after: Seq<Seq<u8>>) -> Seq<Seq<u8>> {
    after.skip(before.len() as int)
}

/// One block or two, the pieces joined together are the same padded message.
proof fn joined_blocks_are_padded(tail: Seq<u8>, length: Seq<u8>, blocks: Seq<Seq<u8>>)
    requires
        tail.len() < 64,
        blocks =~= if tail.len() < 56 {
            seq![tail + seq![0x80u8] + zeros(55 - tail.len()) + length]
        } else {
            seq![tail + seq![0x80u8] + zeros(63 - tail.len()), zeros(56) + length]
        },
    ensures joined(blocks) == tail + seq![0x80u8] + zeros(fewest_zeros(tail.len() as int)) + length,
{
    reveal_with_fuel(joined, 3);
    if tail.len() < 56 {
        assert(blocks.drop_last() =~= seq![]);
    } else {
        assert(blocks.drop_last() =~= seq![blocks[0]]);
        assert(blocks.drop_last().drop_last() =~= seq![]);
        assert(zeros(63 - tail.len()) + zeros(56) =~= zeros(119 - tail.len()));
    }
    assert(joined(blocks) =~= tail + seq![0x80u8] + zeros(fewest_zeros(tail.len() as int)) + length);
}

/// Specification of the `compress` callback that block-buffer's padding functions take. `seen` is a history variable:
/// the sequence of blocks passed to `call` so far, in order.
pub trait Compress {
    /// History variable. The sequence of blocks passed to `call` so far, in order.
    spec fn seen(&self) -> Seq<Seq<u8>>;

    /// Appends the view of the message block to the history `seen()`.
    fn call(&mut self, block: &[u8; 64])
        ensures final(self).seen() == old(self).seen().push(block@);
}

/// `assume_specification` for `u64::to_be_bytes`: the result is the 8-byte big-endian encoding of x.
#[verus::trusted]
pub assume_specification[ u64::to_be_bytes ](x: u64) -> (bytes: [u8; 8])
    ensures bytes@ == big_endian(x as int);

/// `assume_specification` for `<[T]>::fill`: the length is unchanged and every element is a clone of `value`
/// (`cloned`).
#[verus::trusted]
pub assume_specification<T: Clone>[ <[T]>::fill ](slice: &mut [T], value: T)
    ensures
        final(slice)@.len() == old(slice)@.len(),
        forall|i: int| 0 <= i < old(slice)@.len() ==> cloned(value, #[trigger] final(slice)@[i]);

/// Block size of SHA-256 in bytes, represented as a type.
pub struct BS;
impl BS {
    /// Section 5.2.1. A 512-bit message block occupies 64 bytes, as a `usize`.
    pub const USIZE: usize = 64;
}

/// Model of block-buffer’s array type, specialised here to a message block of 64 bytes.
pub struct Array<T, N>(core::marker::PhantomData<(T, N)>);
impl Array<u8, BS> {
    /// Returns a 64-byte array with every byte equal to zero.
    fn default() -> (r: [u8; 64])
        ensures r@ == zeros(64),
    { let r = [0u8; 64]; assert(r@ =~= zeros(64)); r }
}

/// `external_body` type. Verus does not see the fields of block-buffer’s `BlockBuffer`. The unsafe code that reads
/// them is outside the proof.
#[verifier::external_body]
pub struct BlockBuffer { bytes: [u8; 64], position: usize }

impl BlockBuffer {
    /// `uninterp spec fn`. The abstract value of the buffer is the bytes of the message received since the last complete
    /// block. The specifications of `get_pos`, `get_data` and `reset` constrain it.
    #[verus::trusted]
    pub uninterp spec fn data(&self) -> Seq<u8>;

    /// `external_body`: block-buffer's `get_pos` returns the number of buffered bytes, which is less than 64. The body is
    /// not verified.
    #[verus::trusted]
    #[verifier::external_body]
    fn get_pos(&self) -> (position: usize)
        ensures position == self.data().len(), position < 64,
    { self.position }

    /// `external_body`: block-buffer's `get_data` returns the buffered bytes as a slice of fewer than 64 bytes. The body
    /// is not verified.
    #[verus::trusted]
    #[verifier::external_body]
    fn get_data(&self) -> (data: &[u8])
        ensures data@ == self.data(), data@.len() < 64,
    { &self.bytes[..self.position] }

    /// `external_body`: block-buffer's `reset` leaves no buffered bytes. The body is not verified.
    #[verus::trusted]
    #[verifier::external_body]
    fn reset(&mut self)
        ensures final(self).data().len() == 0,
    { self.position = 0; }

    /// Returns the number of bytes in a SHA-256 message block.
    fn size(&self) -> (n: usize)
        ensures n == 64,
    { BS::USIZE }
}

/// Extensionality of Seq: equal lengths and equal elements at every index imply equality.
proof fn equal_if_equal_everywhere<A>(a: Seq<A>, b: Seq<A>)
    ensures (a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] == b[i]) ==> a == b,
{
    if a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] == b[i] {
        assert(a =~= b);
    }
}

/// `start` is a prefix of `whole`.
pub open spec fn starts_with<A>(whole: Seq<A>, start: Seq<A>) -> bool {
    whole.len() >= start.len() && whole.take(start.len() as int) == start
}

/// `end` is a suffix of `whole` when `whole.len() >= end.len()`. Otherwise `Seq::skip` calls `Seq::subrange` outside
/// its `recommends` clause.
pub open spec fn ends_with<A>(whole: Seq<A>, end: Seq<A>) -> bool {
    whole.skip(whole.len() - end.len()) == end
}

} // verus!

property! {
    /// Returns the buffered bytes zero-padded to one 64-byte block, and empties the buffer.
    impl BlockBuffer
    fn pad_with_zeros(&mut self) -> (res: [u8; 64])

    on entry {
        "buffered: the buffered bytes, self.data(), on entry" => [let buffered = self.data()],
    }
    on return {
        "block: the view of the returned array, 64 bytes" => [let block = res@],
        "remaining: the buffered bytes, self.data(), on return" => [let remaining = self.data()],
    }
    ensures {
        "at_most_64_buffered: at most 64 bytes are buffered on entry"
            => [buffered.len() <= 64],
        "buffered_is_prefix: buffered is a prefix of block"
            => [starts_with(block, buffered)],
        "zero_fill: every byte of block from index buffered.len() onwards is 0x00"
            => [forall|i: int| buffered.len() <= i < block.len() ==> block[i] == 0],
        "buffer_empty: the buffer is empty on return"
            => [remaining.len() == 0],
    }
    implementation {
        let mut res = Array::<u8, BS>::default();
        let data = self.get_data();
        res[..data.len()].copy_from_slice(data);
        self.reset();
        proof {
            equal_if_equal_everywhere(res@.take(old(self).data().len() as int), old(self).data());
        }
        res
    }
}

property! {
    /// Passes the buffered bytes, `delim`, zero bytes and `suffix` to `compress`, as one 64-byte block or two.
    impl BlockBuffer
    pub fn digest_pad(&mut self, delim: u8, suffix: &[u8], compress: &mut impl Compress)

    on entry {
        "tail: the buffered bytes, self.data(), on entry" => [let tail = self.data()],
        "tail_len: the length of tail in bytes" => [let tail_len = tail.len() as int],
        "suffix_bytes: the view of suffix, a Seq<u8>" => [let suffix_bytes = suffix@],
        "blocks_before: the history `compress.seen()` on entry: every block passed to compress before this call" => [let blocks_before = compress.seen()],
    }
    on return {
        "blocks_after: the history `compress.seen()` on return" => [let blocks_after = compress.seen()],
        "blocks: the blocks passed to compress during this call" => [let blocks = new_blocks(blocks_before, blocks_after)],
        "padded: the concatenation of blocks" => [let padded = joined(blocks)],
        "remaining: the buffered bytes, self.data(), on return" => [let remaining = self.data()],
    }
    requires {
        "suffix_len_is_8: suffix is 8 bytes long"
            => [suffix_bytes.len() == 8],
    }
    ensures {
        "tail_len_under_64: fewer than 64 bytes are buffered on entry"
            => [tail_len < 64],
        "earlier_blocks_unchanged: frame condition on the history: blocks_after is blocks_before followed by blocks"
            => [blocks_after == blocks_before + blocks],
        "one_block: if tail_len < 56, exactly one block is passed to compress"
            => [tail_len < 56 ==> blocks.len() == 1],
        "two_blocks: if tail_len >= 56, exactly two blocks are passed to compress"
            => [tail_len >= 56 ==> blocks.len() == 2],
        "whole_blocks: every element of blocks is 64 bytes long"
            => [forall|i: int| 0 <= i < blocks.len() ==> #[trigger] blocks[i].len() == 64],
        "tail_is_prefix: tail is a prefix of padded"
            => [starts_with(padded, tail)],
        "delim_at_tail_len: the byte of padded at index tail_len is delim"
            => [padded[tail_len] == delim],
        "zeros: every byte of padded strictly between delim and the final 8 bytes is 0x00"
            => [forall|i: int| tail_len < i < padded.len() - 8 ==> padded[i] == 0],
        "suffix_is_suffix_of_padded: suffix_bytes is a suffix of padded"
            => [ends_with(padded, suffix_bytes)],
        "buffer_empty: the buffer is empty on return"
            => [remaining.len() == 0],
    }
    implementation {
        assert!(suffix.len() <= BS::USIZE, "suffix is too long");
        let pos = self.get_pos();
        let mut buf = self.pad_with_zeros();
        buf[pos] = delim;

        let ghost tail = old(self).data();
        let ghost seen = old(compress).seen();
        let n = self.size() - suffix.len();
        if self.size() - pos - 1 < suffix.len() {
            compress.call(&buf);
            buf.fill(0);
            buf[n..].copy_from_slice(suffix);
            compress.call(&buf);
        } else {
            buf[n..].copy_from_slice(suffix);
            compress.call(&buf);
        }
        self.reset();
        proof {
            let blocks = new_blocks(seen, compress.seen());
            let padded = joined(blocks);
            joined_two(blocks);
            equal_if_equal_everywhere(compress.seen(), seen + blocks);
            equal_if_equal_everywhere(padded.take(tail.len() as int), tail);
            equal_if_equal_everywhere(padded.skip(padded.len() - 8), suffix@);
        }
    }
}

property! {
    /// `finalize` calls this once, after every complete message block has been processed. Pads the buffered bytes as
    /// section 5.1.1 specifies and passes the result to `compress`.
    impl BlockBuffer
    pub fn len64_padding_be(&mut self, data_len: u64, compress: &mut impl Compress, ghost earlier_blocks: int)

    on entry {
        "tail: the buffered bytes, `self.data()`, on entry: the final incomplete block of the message" => [let tail = self.data()],
        "tail_len: the length of tail in bytes" => [let tail_len = tail.len() as int],
        "length_in_bits: ℓ, the length of the whole message in bits: 512 per message block already processed plus 8 per buffered byte"
            => [let length_in_bits = 512 * earlier_blocks + 8 * tail_len],
        "blocks_before: the history `compress.seen()` on entry: every block passed to compress before this call" => [let blocks_before = compress.seen()],
    }
    on return {
        "blocks_after: the history `compress.seen()` on return" => [let blocks_after = compress.seen()],
        "padded: the concatenation of the blocks passed to compress during this call" => [let padded = joined(new_blocks(blocks_before, blocks_after))],
    }
    requires {
        "earlier_blocks_non_negative: earlier_blocks is non-negative"
            => [earlier_blocks >= 0],
        "data_len_in_bits: data_len equals ℓ, length_in_bits"
            => [data_len == length_in_bits],
    }
    ensures {
        "tail_is_prefix: tail is a prefix of padded"
            => [starts_with(padded, tail)],
        "one_bit: the byte of padded at index tail_len is 0x80: the bit “1” of section 5.1.1 and the first seven of the k zero bits"
            => [padded[tail_len] == 0x80],
        "zeros: every byte of padded strictly between the 0x80 and the final 8 bytes is 0x00: the remaining zero bits"
            => [forall|i: int| tail_len < i < padded.len() - 8 ==> padded[i] == 0],
        "length: the final 8 bytes of padded are the 64-bit block equal to ℓ (section 5.1.1), most significant byte first"
            => [ends_with(padded, big_endian(length_in_bits))],
        "zero_bytes_under_64: the number of zero bytes after the 0x80 is at least 0 and less than 64"
            => [0 <= padded.len() - (tail_len + 1 + 8) < 64],
        "whole_blocks: the length of padded is a multiple of 64 bytes, 512 bits (section 5.1.1)"
            => [padded.len() % 64 == 0],
        "earlier_blocks_unchanged: frame condition on the history: blocks_before is a prefix of blocks_after"
            => [starts_with(blocks_after, blocks_before)],
    }
    implementation {
        hide(big_endian);
        self.digest_pad(0x80, &data_len.to_be_bytes(), compress);
        proof {
            let seen = old(compress).seen();
            joined_two(new_blocks(seen, compress.seen()));
            equal_if_equal_everywhere(compress.seen().take(seen.len() as int), seen);
        }
    }
}

verus! {

/// Equivalence lemma: `pad_with_zeros::postcondition`, the conjunction of the named `ensures` clauses, equals the
/// closed form `res@ == b0.data() + zeros(64 - b0.data().len()) && b1.data().len() == 0`.
proof fn pad_with_zeros_equals_original(b0: BlockBuffer, b1: BlockBuffer, res: [u8; 64])
    ensures
        pad_with_zeros::postcondition((b0, b1), res) == ((res@ == b0.data() + zeros(64 - b0.data().len())) && (b1.data().len() == 0)),
{
    let w = b0.data();
    assert(res@.len() == 64);
    if pad_with_zeros::postcondition((b0, b1), res) {
        assert(res@ =~= w + zeros(64 - w.len()));
    }
    if res@ == w + zeros(64 - w.len()) {
        assert(res@.take(w.len() as int) =~= w);
    }
}

/// Equivalence lemma: under the precondition, `digest_pad::postcondition` equals the closed form `c1.seen() ==
/// c0.seen() + digest_pad_blocks(..)` with fewer than 64 bytes buffered on entry and none on return.
proof fn digest_pad_equals_original<C: Compress>(b0: BlockBuffer, b1: BlockBuffer, c0: C, c1: C, delim: u8, suffix: &[u8])
    ensures
        digest_pad::precondition(b0, delim, suffix, c0) == ((suffix@.len() == 8)),
        digest_pad::precondition(b0, delim, suffix, c0) ==> (
            digest_pad::postcondition((b0, b1), delim, suffix, (c0, c1)) == ((b0.data().len() < 64) && (c1.seen() == c0.seen() + (if b0.data().len() < 56 { seq![b0.data() + seq![delim] + zeros(55 - b0.data().len()) + suffix@] } else { seq![b0.data() + seq![delim] + zeros(63 - b0.data().len()), zeros(56) + suffix@] })) && (b1.data().len() == 0))),
{
    let (t, s, before, after) = (b0.data(), suffix@, c0.seen(), c1.seen());
    if s.len() == 8 && t.len() < 64 {
        if after == before + digest_pad_blocks(t, delim, s) {
            original_blocks_imply_clauses(t, delim, s, before, after);
        }
        if digest_pad::postcondition((b0, b1), delim, suffix, (c0, c1)) {
            clauses_imply_original_blocks(t, delim, s, before, after);
        }
    }
}

/// The closed form of the blocks `digest_pad` passes to `compress`: the buffered bytes t, `delim`, zero bytes and the
/// 8-byte suffix s as one 64-byte block when t has fewer than 56 bytes, otherwise as two.
pub open spec fn digest_pad_blocks(t: Seq<u8>, delim: u8, s: Seq<u8>) -> Seq<Seq<u8>> {
    if t.len() < 56 {
        seq![t + seq![delim] + zeros(55 - t.len()) + s]
    } else {
        seq![t + seq![delim] + zeros(63 - t.len()), zeros(56) + s]
    }
}

/// One direction of `digest_pad_equals_original`: the closed form implies every named clause.
proof fn original_blocks_imply_clauses(t: Seq<u8>, delim: u8, s: Seq<u8>, before: Seq<Seq<u8>>, after: Seq<Seq<u8>>)
    requires s.len() == 8, t.len() < 64, after == before + digest_pad_blocks(t, delim, s),
    ensures ({
        let blocks = new_blocks(before, after);
        let padded = joined(blocks);
        &&& after == before + blocks
        &&& t.len() < 56 ==> blocks.len() == 1
        &&& t.len() >= 56 ==> blocks.len() == 2
        &&& forall|i: int| 0 <= i < blocks.len() ==> #[trigger] blocks[i].len() == 64
        &&& starts_with(padded, t)
        &&& padded[t.len() as int] == delim
        &&& forall|i: int| t.len() < i < padded.len() - 8 ==> padded[i] == 0
        &&& ends_with(padded, s)
    }),
{
    let expected = digest_pad_blocks(t, delim, s);
    let blocks = new_blocks(before, after);
    assert(blocks =~= expected);
    let p = joined(expected);
    joined_two(expected);
    if t.len() < 56 {
        assert(p =~= t + seq![delim] + zeros(55 - t.len()) + s);
    } else {
        assert(p =~= t + seq![delim] + zeros(63 - t.len()) + zeros(56) + s);
    }
    assert(p.take(t.len() as int) =~= t);
    assert(p.skip(p.len() - 8) =~= s);
}

/// The other direction of `digest_pad_equals_original`: the named clauses imply the closed form.
proof fn clauses_imply_original_blocks(t: Seq<u8>, delim: u8, s: Seq<u8>, before: Seq<Seq<u8>>, after: Seq<Seq<u8>>)
    requires
        s.len() == 8,
        t.len() < 64,
        ({
            let blocks = new_blocks(before, after);
            let padded = joined(blocks);
            &&& after == before + blocks
            &&& t.len() < 56 ==> blocks.len() == 1
            &&& t.len() >= 56 ==> blocks.len() == 2
            &&& forall|i: int| 0 <= i < blocks.len() ==> #[trigger] blocks[i].len() == 64
            &&& starts_with(padded, t)
            &&& padded[t.len() as int] == delim
            &&& forall|i: int| t.len() < i < padded.len() - 8 ==> padded[i] == 0
            &&& ends_with(padded, s)
        }),
    ensures after == before + digest_pad_blocks(t, delim, s),
{
    let expected = digest_pad_blocks(t, delim, s);
    let blocks = new_blocks(before, after);
    let p = joined(expected);
    let q = joined(blocks);
    joined_two(expected);
    joined_two(blocks);
    if t.len() < 56 {
        assert(p =~= t + seq![delim] + zeros(55 - t.len()) + s);
    } else {
        assert(p =~= t + seq![delim] + zeros(63 - t.len()) + zeros(56) + s);
    }
    assert(q.len() == p.len());
    assert forall|i: int| 0 <= i < q.len() implies q[i] == p[i] by {
        if i < t.len() {
            assert(q.take(t.len() as int)[i] == q[i]);
        } else if i >= q.len() - 8 {
            assert(q.skip(q.len() - 8)[i - (q.len() - 8)] == q[i]);
        }
    }
    assert(q =~= p);
    if t.len() >= 56 {
        assert(blocks[0] =~= q.take(64));
        assert(blocks[1] =~= q.skip(64));
        assert(expected[0] =~= p.take(64));
        assert(expected[1] =~= p.skip(64));
    }
    assert(blocks =~= expected);
}

/// For one or two 64-byte blocks, joined(blocks) is the first block followed by the second.
proof fn joined_two(blocks: Seq<Seq<u8>>)
    ensures
        blocks.len() == 1 ==> joined(blocks) == blocks[0],
        blocks.len() == 2 ==> joined(blocks) == blocks[0] + blocks[1],
{
    reveal_with_fuel(joined, 3);
    if blocks.len() == 1 {
        assert(blocks.drop_last() =~= seq![]);
        assert(joined(blocks) =~= blocks[0]);
    }
    if blocks.len() == 2 {
        assert(blocks.drop_last() =~= seq![blocks[0]]);
        assert(blocks.drop_last().drop_last() =~= seq![]);
        assert(joined(blocks) =~= blocks[0] + blocks[1]);
    }
}

/// Equivalence lemma: `len64_padding_be::postcondition` equals the closed form `joined(new_blocks(..)) ==
/// fips_padded(b0.data(), message_bits(..))` conjoined with `c0.seen()` being a prefix of `c1.seen()`. The prefix
/// includes a length bound. `Seq::take(n)` calls `Seq::subrange(0, n)`, which recommends `0 <= n <= self.len()`.
proof fn len64_padding_be_equals_original<C: Compress>(b0: BlockBuffer, b1: BlockBuffer, c0: C, c1: C, data_len: u64, earlier_blocks: int)
    ensures
        len64_padding_be::precondition(b0, data_len, c0, earlier_blocks) == ((earlier_blocks >= 0) && (data_len == message_bits(earlier_blocks, b0.data().len() as int))),
        len64_padding_be::postcondition((b0, b1), data_len, (c0, c1), earlier_blocks)
            == (((joined(new_blocks(c0.seen(), c1.seen())) == fips_padded(b0.data(), message_bits(earlier_blocks, b0.data().len() as int))) && (c1.seen().take(c0.seen().len() as int) == c0.seen())) && c1.seen().len() >= c0.seen().len()),
{
    let m = b0.data();
    let n = m.len() as int;
    let bits = message_bits(earlier_blocks, n);
    let p = joined(new_blocks(c0.seen(), c1.seen()));
    let f = fips_padded(m, bits);
    let z = fewest_zeros(n);
    assert(0 <= z < 64 && (n + 1 + z + 8) % 64 == 0) by {
        assert(0 <= (n + 9) % 64 < 64);
    }
    assert(f.len() == n + 1 + z + 8);
    if p == f {
        assert(p.take(n) =~= m);
        assert(p.skip(p.len() - 8) =~= big_endian(bits));
    }
    if len64_padding_be::postcondition((b0, b1), data_len, (c0, c1), earlier_blocks) {
        let k = p.len() - (n + 9);
        assert(k == z) by {
            assert((n + 9 + k) % 64 == 0);
            assert((n + 9 + z) % 64 == 0);
        }
        assert forall|i: int| 0 <= i < p.len() implies p[i] == f[i] by {
            if i < n {
                assert(p.take(n)[i] == p[i]);
            } else if i >= p.len() - 8 {
                assert(p.skip(p.len() - 8)[i - (p.len() - 8)] == p[i]);
            }
        }
        assert(p =~= f);
    }
}

} // verus!
