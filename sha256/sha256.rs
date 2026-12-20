// SHA-256 as RustCrypto computes it (sha2 0.11.0 and block-buffer 0.12.0, MIT or Apache-2.0), checked against
// FIPS 180-4 in one file. Written by build.py from the pieces padding_build.py and compress/build.py write.
// The function bodies and constants are copied from the published crates. Nobody retyped them.
//
// Read it beside the standard. First come the standard's definitions, in the standard's order. Then RustCrypto's
// code, each function under a contract written as named clauses. Then the proofs. The last function, finalize,
// says: if the state is the hash value of the earlier whole blocks, the 32 bytes it writes are the SHA-256 digest
// of the whole message. fips.json links the standard's phrases to the definitions and clauses that state them.
#![recursion_limit = "1024"]
#![allow(non_snake_case, non_upper_case_globals, unused_mut, unused_variables, dead_code)]
use vstd::prelude::*;
use vstd::wrapping::u32_specs as std32;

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

// ===================== Section 3.1: bit strings and integers =====================

/// `spec fn` in the trusted closure of `u32::from_be_bytes`. Section 3.1. The 32-bit word whose big-endian encoding is
/// the given 4 bytes.
#[verus::trusted(spec)]
pub open spec fn word(bytes: Seq<u8>) -> u32 {
    (bytes[0] * 0x100_0000 + bytes[1] * 0x1_0000 + bytes[2] * 0x100 + bytes[3]) as u32
}

/// `spec fn` in the trusted closure of `u32::to_be_bytes`. Section 3.1. The 4-byte big-endian encoding of a 32-bit
/// word.
#[verus::trusted(spec)]
pub open spec fn bytes_of(x: u32) -> Seq<u8> {
    seq![(x / 0x100_0000) as u8, ((x / 0x1_0000) % 256) as u8, ((x / 0x100) % 256) as u8, (x % 256) as u8]
}

// ===================== Section 3.2: operations on words =====================

/// Section 3.2, operation 2, with w = 32: addition modulo 2^32, `Z = (X + Y) mod 2^32`.
pub open spec fn add(x: u32, y: u32) -> u32 {
    ((x + y) % 0x1_0000_0000) as u32
}

/// Section 3.2, operation 4: the rotate right (circular right shift) operation `ROTR^n(x)`. Used here for 0 < n < 32.
pub open spec fn ROTR(n: u32, x: u32) -> u32 {
    (x >> n) | (x << (32 - n) as u32)
}

/// Section 3.2, operation 3: the right shift operation `SHR^n(x) = x >> n`.
pub open spec fn SHR(n: u32, x: u32) -> u32 {
    x >> n
}

// ===================== Section 4.1.2: the SHA-256 functions =====================

/// Equation (4.2), `Ch`. Bitwise: the bit of y where x has 1, the bit of z where x has 0.
pub open spec fn Ch(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ (!x & z)
}

/// Equation 4.3: the bitwise majority of x, y and z.
pub open spec fn Maj(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ (x & z) ^ (y & z)
}

/// Equation 4.4: Σ0{256}(x).
pub open spec fn Sigma0(x: u32) -> u32 {
    ROTR(2, x) ^ ROTR(13, x) ^ ROTR(22, x)
}

/// Equation 4.5: Σ1{256}(x).
pub open spec fn Sigma1(x: u32) -> u32 {
    ROTR(6, x) ^ ROTR(11, x) ^ ROTR(25, x)
}

/// Equation 4.6: σ0{256}(x).
pub open spec fn sigma0(x: u32) -> u32 {
    ROTR(7, x) ^ ROTR(18, x) ^ SHR(3, x)
}

/// Equation 4.7: σ1{256}(x).
pub open spec fn sigma1(x: u32) -> u32 {
    ROTR(17, x) ^ ROTR(19, x) ^ SHR(10, x)
}

// ===================== Section 4.2.2: the SHA-256 constants =====================

/// Section 4.2.2: the constant 32-bit word `K_t`, 0 <= t <= 63. build.py extracts the sixty-four values from the text
/// of the standard. Outside 0..63 the value is unspecified.
pub open spec fn K(t: int) -> u32 {
    seq![
        0x428a2f98u32, 0x71374491u32, 0xb5c0fbcfu32, 0xe9b5dba5u32, 0x3956c25bu32, 0x59f111f1u32, 0x923f82a4u32, 0xab1c5ed5u32,
        0xd807aa98u32, 0x12835b01u32, 0x243185beu32, 0x550c7dc3u32, 0x72be5d74u32, 0x80deb1feu32, 0x9bdc06a7u32, 0xc19bf174u32,
        0xe49b69c1u32, 0xefbe4786u32, 0x0fc19dc6u32, 0x240ca1ccu32, 0x2de92c6fu32, 0x4a7484aau32, 0x5cb0a9dcu32, 0x76f988dau32,
        0x983e5152u32, 0xa831c66du32, 0xb00327c8u32, 0xbf597fc7u32, 0xc6e00bf3u32, 0xd5a79147u32, 0x06ca6351u32, 0x14292967u32,
        0x27b70a85u32, 0x2e1b2138u32, 0x4d2c6dfcu32, 0x53380d13u32, 0x650a7354u32, 0x766a0abbu32, 0x81c2c92eu32, 0x92722c85u32,
        0xa2bfe8a1u32, 0xa81a664bu32, 0xc24b8b70u32, 0xc76c51a3u32, 0xd192e819u32, 0xd6990624u32, 0xf40e3585u32, 0x106aa070u32,
        0x19a4c116u32, 0x1e376c08u32, 0x2748774cu32, 0x34b0bcb5u32, 0x391c0cb3u32, 0x4ed8aa4au32, 0x5b9cca4fu32, 0x682e6ff3u32,
        0x748f82eeu32, 0x78a5636fu32, 0x84c87814u32, 0x8cc70208u32, 0x90befffau32, 0xa4506cebu32, 0xbef9a3f7u32, 0xc67178f2u32,
    ][t]
}

// ===================== Section 5.1.1: padding the message =====================

/// For n >= 0, n bytes, each 0x00.
pub open spec fn zeros(n: int) -> Seq<u8> {
    Seq::new(n as nat, |i: int| 0u8)
}

/// Section 5.1.1 in bytes: `(64 - (tail_bytes + 1 + 8) % 64) % 64`, the number z of zero bytes after 0x80. Lemma
/// `fewest_zeros_is_least` states that z is the least non-negative solution of `tail_bytes + 1 + z + 8 ≡ 0 (mod 64)`.
pub open spec fn fewest_zeros(tail_bytes: int) -> int {
    (64 - (tail_bytes + 1 + 8) % 64) % 64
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

/// Section 5.1.1 for whole bytes. The value z of `fewest_zeros(n)` is the least non-negative
/// number of zero bytes for which n + 1 + z + 8 is a multiple of 64.
pub proof fn fewest_zeros_is_least(n: int)
    ensures
        0 <= fewest_zeros(n) < 64,
        (n + 1 + fewest_zeros(n) + 8) % 64 == 0,
        forall|j: int| 0 <= j < fewest_zeros(n) ==> #[trigger] ((n + 1 + j + 8) % 64) != 0,
{
}

/// Section 5.1.1. The residue of 448 − (ℓ + 1) modulo 512 is the number k of zero bits.
/// Lemma `fewest_zero_bits_is_least` proves minimality.
pub open spec fn fewest_zero_bits(ell: int) -> int {
    (448 - (ell + 1)) % 512
}

/// Section 5.1.1. The value k of `fewest_zero_bits(ell)` is the least non-negative solution
/// of ℓ + 1 + k ≡ 448 (mod 512).
pub proof fn fewest_zero_bits_is_least(ell: int)
    ensures
        0 <= fewest_zero_bits(ell) < 512,
        (ell + 1 + fewest_zero_bits(ell)) % 512 == 448,
        forall|j: int| 0 <= j < fewest_zero_bits(ell) ==> #[trigger] ((ell + 1 + j) % 512) != 448,
{
}

/// Section 3.1. The bits of a byte sequence in order, most significant bit first in each byte.
pub open spec fn bits(t: Seq<u8>) -> Seq<bool> {
    Seq::new(8 * t.len(), |i: int| ((t[i / 8] >> ((7 - i % 8) as u8)) & 1u8) == 1u8)
}

/// Section 5.1.1. Append one bit set to 1, k zero bits and the 64-bit big-endian
/// representation of the message length ℓ modulo 2^64. Section 6.2 requires ℓ < 2^64.
pub open spec fn fips_padded_bits(m: Seq<bool>) -> Seq<bool> {
    let ell = m.len() as int;
    let k = fewest_zero_bits(ell);
    m + seq![true] + Seq::new(k as nat, |i: int| false) + bits(big_endian(ell))
}

/// Section 5.1.1. The length of the padded message in bits is a multiple of 512.
pub proof fn fips_padded_bits_length(m: Seq<bool>)
    ensures
        fips_padded_bits(m).len() == m.len() + 1 + fewest_zero_bits(m.len() as int) + 64,
        fips_padded_bits(m).len() % 512 == 0,
{
    fewest_zero_bits_is_least(m.len() as int);
}

/// Concatenating two byte sequences concatenates their bits in the order of section 3.1.
proof fn bits_append(a: Seq<u8>, b: Seq<u8>)
    ensures bits(a + b) == bits(a) + bits(b),
{
    assert forall|i: int| 0 <= i < 8 * (a.len() + b.len())
        implies #[trigger] bits(a + b)[i] == (bits(a) + bits(b))[i] by {
        if i >= 8 * a.len() {
            let j = i - 8 * a.len();
            assert(j / 8 == i / 8 - a.len());
            assert(j % 8 == i % 8);
        }
    }
    assert(bits(a + b) =~= bits(a) + bits(b));
}

/// Section 5.1.1 for a message t of whole bytes. The bits of the padded byte sequence
/// equal the padded bit sequence. There are seven zero bits in 0x80 and eight per zero byte.
pub proof fn fips_padded_is_fips_padded_bits(t: Seq<u8>)
    ensures
        fewest_zero_bits(8 * t.len() as int) == 7 + 8 * fewest_zeros(t.len() as int),
        bits(fips_padded(t, 8 * t.len() as int)) == fips_padded_bits(bits(t)),
{
    hide(big_endian);
    let n = t.len() as int;
    let z = fewest_zeros(n);
    let k = fewest_zero_bits(8 * n);
    let marker = seq![0x80u8];
    let pad = marker + zeros(z);
    let length = big_endian(8 * n);
    fewest_zeros_is_least(n);
    fewest_zero_bits_is_least(8 * n);
    assert(k == 7 + 8 * z);
    let target = seq![true] + Seq::new(k as nat, |i: int| false);
    assert forall|i: int| 0 <= i < 1 + k implies #[trigger] bits(pad)[i] == target[i] by {
        let shift = (7 - i % 8) as u8;
        if i == 0 {
            assert(shift == 7);
            assert((0x80u8 >> 7u8) & 1u8 == 1u8) by (bit_vector);
        } else if i < 8 {
            assert(shift < 7);
            assert((0x80u8 >> shift) & 1u8 == 0u8) by (bit_vector)
                requires shift < 7;
        } else {
            assert(pad[i / 8] == 0u8);
            assert((0u8 >> shift) & 1u8 == 0u8) by (bit_vector);
        }
    }
    assert(bits(pad) =~= target);
    assert(fips_padded(t, 8 * n) =~= (t + pad) + length);
    bits_append(t, pad);
    bits_append(t + pad, length);
    assert(bits(fips_padded(t, 8 * n)) =~= fips_padded_bits(bits(t)));
}

// ===================== Section 5.2.1: parsing the message =====================

/// Section 5.2.1: one message block `M(i)`, 64 bytes, parsed into its sixteen 32-bit words `M_0(i)` to `M_15(i)`.
pub open spec fn parse(block: Seq<u8>) -> Seq<u32> {
    Seq::new(16, |t: int| word(block.subrange(4 * t, 4 * t + 4)))
}

/// Section 5.2.1: the padded message parsed into N message blocks `M(1)` to `M(N)`, each as sixteen 32-bit words. N is
/// `padded.len() / 64`.
pub open spec fn blocks_of(padded: Seq<u8>) -> Seq<Seq<u32>> {
    Seq::new(padded.len() / 64, |i: int| parse(padded.subrange(64 * i, 64 * i + 64)))
}

// ===================== Section 5.3.3: the initial hash value =====================

/// Section 5.3.3: the initial hash value H(0). build.py extracts the values from the text of the standard.
pub open spec fn H0() -> Seq<u32> {
    seq![
        0x6a09e667u32, 0xbb67ae85u32, 0x3c6ef372u32, 0xa54ff53au32, 0x510e527fu32, 0x9b05688cu32, 0x1f83d9abu32, 0x5be0cd19u32,
    ]
}

// ===================== Section 6.2: the SHA-256 hash computation =====================

/// Section 6.2.2, step 1: the word `W_t` of the message schedule of message block M, 0 <= t <= 63.
#[verifier::memoize]
pub open spec fn W(M: Seq<u32>, t: int) -> u32
    decreases t,
{
    if t < 16 {
        M[t]
    } else {
        add(add(add(sigma1(W(M, t - 2)), W(M, t - 7)), sigma0(W(M, t - 15))), W(M, t - 16))
    }
}

/// Section 6.2: the eight working variables a, b, c, d, e, f, g and h.
pub struct Vars {
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub d: u32,
    pub e: u32,
    pub f: u32,
    pub g: u32,
    pub h: u32,
}

/// Section 6.2.2, step 2: the working variables initialized with the hash value `H(i-1)`, here H.
pub open spec fn start(H: Seq<u32>) -> Vars {
    Vars { a: H[0], b: H[1], c: H[2], d: H[3], e: H[4], f: H[5], g: H[6], h: H[7] }
}

/// Section 6.2.2, step 3, for one t: the temporary words T1 and T2, then the new working variables. The literature
/// calls this round t.
pub open spec fn round(v: Vars, M: Seq<u32>, t: int) -> Vars {
    let T1 = add(add(add(add(v.h, Sigma1(v.e)), Ch(v.e, v.f, v.g)), K(t)), W(M, t));
    let T2 = add(Sigma0(v.a), Maj(v.a, v.b, v.c));
    Vars { h: v.g, g: v.f, f: v.e, e: add(v.d, T1), d: v.c, c: v.b, b: v.a, a: add(T1, T2) }
}

/// Section 6.2.2, step 3, for t = 0 to n - 1: the working variables after n rounds.
pub open spec fn rounds(v: Vars, M: Seq<u32>, n: int) -> Vars
    decreases n,
{
    if n <= 0 { v } else { round(rounds(v, M, n - 1), M, n - 1) }
}

/// Section 6.2.2, steps 1 to 4, for one message block: the hash value `H(i)` from `H(i-1)` = H and `M(i)` = M. The
/// literature calls this the SHA-256 compression function.
pub open spec fn hash_block(H: Seq<u32>, M: Seq<u32>) -> Seq<u32> {
    let v = rounds(start(H), M, 64);
    seq![add(v.a, H[0]), add(v.b, H[1]), add(v.c, H[2]), add(v.d, H[3]),
         add(v.e, H[4]), add(v.f, H[5]), add(v.g, H[6]), add(v.h, H[7])]
}

/// Section 6.2.2, "For i = 1 to N": the left fold of `hash_block` over `blocks` from the hash value H. Each message
/// block is processed in order.
pub open spec fn hash_blocks(H: Seq<u32>, blocks: Seq<Seq<u32>>) -> Seq<u32>
    decreases blocks.len(),
{
    if blocks.len() == 0 { H } else { hash_block(hash_blocks(H, blocks.drop_last()), blocks.last()) }
}

/// Section 6.2: the final hash value `H(N)` of a message of whole bytes. The standard restricts SHA-256 to ℓ < 2^64;
/// this function is total, and beyond that bound the length block holds ℓ mod 2^64.
pub open spec fn sha256(message: Seq<u8>) -> Seq<u32> {
    hash_blocks(H0(), blocks_of(fips_padded(message, 8 * message.len() as int)))
}

/// Section 6.2.2, after the last block: the 256-bit message digest `H_0(N) || H_1(N) || … || H_7(N)`, each word as 4
/// bytes in the big-endian convention of section 3.1.
pub open spec fn digest(message: Seq<u8>) -> Seq<u8> {
    let H = sha256(message);
    bytes_of(H[0]) + bytes_of(H[1]) + bytes_of(H[2]) + bytes_of(H[3])
        + bytes_of(H[4]) + bytes_of(H[5]) + bytes_of(H[6]) + bytes_of(H[7])
}

} // verus!

verus! {

// ===================== Definitions used in the contracts =====================

/// ℓ, the message length in bits (section 5.1.1): 512 for each message block already processed plus 8 for each
/// buffered byte.
pub open spec fn message_bits(earlier_blocks: int, tail_bytes: int) -> int {
    512 * earlier_blocks + 8 * tail_bytes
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

/// `parse` applied to each 64-byte array: each message block as sixteen 32-bit words (section 5.2.1).
pub open spec fn words(blocks: Seq<[u8; 64]>) -> Seq<Seq<u32>> {
    blocks.map_values(|b: [u8; 64]| parse(b@))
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

// ===================== RustCrypto sha2 0.11.0, consts.rs: the constants =====================

/// sha2 consts.rs, `K32`: the sixty-four constant words. `K32[t] == K(t)` for 0 <= t < 64, proved by computation.
pub(crate) exec static K32: [u32; 64]
    ensures forall|t: int| #![trigger K32[t]] #![trigger K(t)] 0 <= t < 64 ==> K32[t] == K(t),
{
    let k = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];
    proof { assert forall|t: int| 0 <= t < 64 implies #[trigger] k[t] == K(t) by { assert(k@ =~= Seq::new(64, |t: int| K(t))) by (compute); } }
    k
}

/// Section 6.2. A SHA-256 hash value consists of eight 32-bit words.
pub(crate) type State256 = [u32; 8];

/// consts.rs: the initial hash value. It equals H(0) of section 5.3.3.
pub(crate) exec const H256_256: State256
    ensures H256_256@ == H0(),
{
    let h = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];
    proof { assert(h@ =~= H0()); }
    h
}

// ===================== Rust standard library: assumed specifications =====================

/// `assume_specification` for `u32::from_be_bytes`: the result is the 32-bit word whose big-endian encoding is the 4
/// bytes.
#[verus::trusted]
pub assume_specification[ u32::from_be_bytes ](bytes: [u8; 4]) -> (r: u32)
    ensures r == word(bytes@);

/// `external_type_specification` for `core::array::TryFromSliceError`, with `external_body`: Verus knows the type and
/// none of its fields.
#[verus::trusted]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTryFromSliceError(core::array::TryFromSliceError);

/// `assume_specification` for `<[T; N]>::try_from(&[T])`: the result is `Ok` if and only if the slice has length N,
/// and then the array has the elements of the slice.
#[verus::trusted]
pub assume_specification<'a, T: Copy, const N: usize>[ <[T; N] as core::convert::TryFrom<&'a [T]>>::try_from ](slice: &[T]) -> (r: Result<[T; N], core::array::TryFromSliceError>)
    ensures
        r is Ok <==> slice@.len() == N,
        r is Ok ==> r->Ok_0@ == slice@;

/// `assume_specification` for `core::array::from_fn`: requires the precondition of f at every i < N (`call_requires`);
/// ensures element i of the result satisfies the postcondition of f at i (`call_ensures`). It does not state the order
/// of the calls.
#[verus::trusted]
pub assume_specification<T, const N: usize, F: FnMut(usize) -> T>[ core::array::from_fn ](f: F) -> (r: [T; N])
    requires forall|i: usize| i < N ==> call_requires(f, (i,)),
    ensures forall|i: usize| i < N ==> call_ensures(f, (i,), #[trigger] r[i as int]);

/// `assume_specification` for `u32::to_be_bytes`: the result is the 4-byte big-endian encoding of x.
#[verus::trusted]
pub assume_specification[ u32::to_be_bytes ](x: u32) -> (bytes: [u8; 4])
    ensures bytes@ == bytes_of(x);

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

} // verus!

// ===================== RustCrypto sha2 0.11.0, soft.rs and compact.rs: compression =====================

property! {
    /// sha2 soft.rs. Parses a 64-byte message block into the sixteen words of section 5.2.1.
    fn to_u32s(block: &[u8; 64]) -> (words: [u32; 16])

    ensures {
        "sixteen_words: words is the sixteen 32-bit words `M_0(i)` to `M_15(i)` of the message block `block` (section 5.2.1)"
            => [words@ == parse(block@)],
    }
    implementation {
        core::array::from_fn(|i: usize| -> (w: u32)
            requires i < 16,
            ensures w == word(block@.subrange(4 * i as int, 4 * i + 4)),
        {
            let chunk = <[u8; 4]>::try_from(&block[4 * i..][..4]).unwrap();
            proof { assert(chunk@ =~= block@.subrange(4 * i as int, 4 * i + 4)); }
            u32::from_be_bytes(chunk)
        })
    }
}

property! {
    /// sha2 compact.rs. Section 6.2.2, steps 1 to 4, for one message block.
    fn compress_u32(state: &mut [u32; 8], mut block: [u32; 16])

    on entry {
        "before: `H(i-1)`: the view of state on entry" => [let before = state@],
    }
    on return {
        "after: `H(i)`: the view of state on return" => [let after = state@],
    }
    ensures {
        "next_hash_value: after is the hash value `H(i)` that section 6.2.2, steps 1 to 4, computes from `H(i-1)` = before and `M(i)` = block"
            => [after == hash_block(before, block@)],
    }
    implementation {
        hide(K);
        hide(W);
        hide(round);
        hide(rounds);
        hide(hash_block);
        let ghost H = state@;
        let ghost M = block@;
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;

        proof { rounds_none(start(H), M); }
        for i in 0..64
        invariant
            state@ == H,
            (Vars { a, b, c, d, e, f, g, h }) == rounds(start(H), M, i as int),
            forall|t: int| i <= t < 16 ==> #[trigger] block[t] == M[t],
            forall|t: int| 0 <= t < i && i <= t + 16 ==> #[trigger] W(M, t) == block[t % 16], {
            let ghost block0 = block;
            let w = if i < 16 {
                proof { schedule_start(M, i as int); }
                block[i]
            } else {
                let w15 = block[(i - 15) % 16];
                let s0 = (w15.rotate_right(7)) ^ (w15.rotate_right(18)) ^ (w15 >> 3);
                let w2 = block[(i - 2) % 16];
                let s1 = (w2.rotate_right(17)) ^ (w2.rotate_right(19)) ^ (w2 >> 10);
                let new_w = block[(i - 16) % 16]
                    .wrapping_add(s0)
                    .wrapping_add(block[(i - 7) % 16])
                    .wrapping_add(s1);
                proof { schedule_word(M, i as int, block[(i - 16) % 16], w15, block[(i - 7) % 16], w2); }
                block[i % 16] = new_w;
                new_w
            };

            proof {
                assert(w == W(M, i as int));
                assert forall|t: int| 0 <= t < i + 1 && i + 1 <= t + 16 implies #[trigger] W(M, t) == block[t % 16] by {
                    if t < i { assert(W(M, t) == block0[t % 16]); }
                }
                code_round(Vars { a, b, c, d, e, f, g, h }, M, i as int, w);
                rounds_step(start(H), M, i as int);
            }
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = s1
                .wrapping_add(ch)
                .wrapping_add(K32[i])
                .wrapping_add(w)
                .wrapping_add(h);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }

        state[0] = state[0].wrapping_add(a);
        state[1] = state[1].wrapping_add(b);
        state[2] = state[2].wrapping_add(c);
        state[3] = state[3].wrapping_add(d);
        state[4] = state[4].wrapping_add(e);
        state[5] = state[5].wrapping_add(f);
        state[6] = state[6].wrapping_add(g);
        state[7] = state[7].wrapping_add(h);
        proof {
            last_step(H, M, Vars { a, b, c, d, e, f, g, h });
            assert(state@ =~= hash_block(H, M));
        }
    }
}

property! {
    /// sha2 compact.rs: section 6.2.2, steps 1 to 4, applied to each message block of `blocks` in order.
    pub fn compress(state: &mut [u32; 8], blocks: &[[u8; 64]])

    on entry {
        "before: the hash value: the view of state on entry" => [let before = state@],
    }
    on return {
        "after: the hash value: the view of state on return" => [let after = state@],
    }
    ensures {
        "every_block_in_order: after is the hash value reached from before by processing each message block of blocks in order (section 6.2.2)"
            => [after == hash_blocks(before, words(blocks@))],
    }
    implementation {
        let ghost H = state@;
        for block in it: blocks.iter()
            invariant state@ == hash_blocks(H, words(blocks@.take(it.index@ as int))),
        {
            proof {
                assert(words(blocks@.take(it.index@ + 1)).drop_last() =~= words(blocks@.take(it.index@ as int)));
            }
            compress_u32(state, to_u32s(block));
        }
        proof { assert(blocks@.take(blocks@.len() as int) =~= blocks@); }
    }
}

verus! {

// ===================== RustCrypto block-buffer 0.12.0: buffering and padding =====================

/// Block size of SHA-256 in bytes, represented as a type.
pub struct BS;

impl BS {
    /// Section 5.2.1. A 512-bit message block occupies 64 bytes, as a `usize`.
    pub const USIZE: usize = 64;
}

impl BS {
    /// Section 5.2.1. A 512-bit message block occupies 64 bytes, as a `u64`.
    pub const U64: u64 = 64;
}

/// Model of block-buffer’s array type, specialised here to a message block of 64 bytes.
pub struct Array<T, N>(core::marker::PhantomData<(T, N)>);

impl Array<u8, BS> {
    /// Returns a 64-byte array with every byte equal to zero.
    fn default() -> (r: [u8; 64])
        ensures r@ == zeros(64),
    { let r = [0u8; 64]; assert(r@ =~= zeros(64)); r }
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

// ===================== RustCrypto sha2 0.11.0, block_api.rs: finalization =====================

/// The hash value after processing `block_len` complete message blocks, and the count of those blocks.
pub struct Sha256VarCore {
    state: State256,
    block_len: u64,
}

} // verus!

property! {
    /// block_api.rs, the first two statements of finalize_variable_core: the message length in bits.
    impl Sha256VarCore
    fn message_length_in_bits(&self, buffer: &BlockBuffer) -> (bit_len: u64)

    on entry {
        "earlier_blocks: the number of message blocks processed before finalization" => [let earlier_blocks = self.block_len as int],
        "buffered_len: the number of buffered bytes" => [let buffered_len = buffer.data().len() as int],
    }
    requires {
        "message_under_2_64_bits: ℓ < 2^64, the bound of section 6.2"
            => [message_bits(earlier_blocks, buffered_len) < 0x1_0000_0000_0000_0000],
    }
    ensures {
        "length: bit_len is ℓ, the length of the whole message in bits"
            => [bit_len == message_bits(earlier_blocks, buffered_len)],
    }
    implementation {
        let bs = BS::U64;
        let bit_len = 8 * (buffer.get_pos() as u64 + bs * self.block_len);
        bit_len
    }
}

verus! {

/// Models the callback `|b| compress256(&mut self.state, &[b.0])` in `finalize_variable_core`. `state` holds the hash
/// value. `call` processes one message block. `arrays` is a ghost field: every message block processed so far, in
/// order.
struct Compressor {
    state: [u32; 8],
    arrays: Ghost<Seq<[u8; 64]>>,
}

impl Compressor {
    /// Type invariant: the view of `state` is the hash value `H(n)` reached from the initial hash value `H(0)` by
    /// processing the n message blocks of `arrays` in order.
    #[verifier::type_invariant]
    spec fn state_follows_the_blocks(self) -> bool {
        self.state@ == hash_blocks(H0(), words(self.arrays@))
    }
}

} // verus!

property! {
    /// Constructs a Compressor from the hash value after the earlier blocks.
    impl Compressor
    fn new(state: [u32; 8], ghost earlier: Seq<[u8; 64]>) -> (c: Compressor)

    requires {
        "state_is_hash_of_earlier: state is the hash value `H(n)` reached from the initial hash value `H(0)` by processing the n message blocks of earlier in order"
            => [state@ == hash_blocks(H0(), words(earlier))],
    }
    ensures {
        "earlier_recorded: the ghost field arrays equals earlier"
            => [c.arrays@ == earlier],
        "earlier_seen: the history `seen()` equals earlier, each array as its view"
            => [c.seen() == earlier.map_values(|b: [u8; 64]| b@)],
    }
    implementation {
        Compressor { state, arrays: Ghost(earlier) }
    }
}

verus! {

impl Compress for Compressor {
    /// The history of processed message blocks, each array as its view.
    closed spec fn seen(&self) -> Seq<Seq<u8>> {
        self.arrays@.map_values(|b: [u8; 64]| b@)
    }

    /// Processes one message block and appends it to the ghost field `arrays`.
    fn call(&mut self, block: &[u8; 64]) {
        hide(hash_block);
        hide(parse);
        proof { use_type_invariant(&*self); }
        let mut state = self.state;
        let one = [*block];
        compress(&mut state, &one);
        let ghost arrays = self.arrays@.push(*block);
        proof {
            let before = words(self.arrays@);
            assert(one@ =~= seq![*block]);
            assert(words(seq![*block]).drop_last() =~= Seq::<Seq<u32>>::empty());
            assert(words(seq![*block]).last() == parse(block@));
            assert(hash_blocks(self.state@, Seq::<Seq<u32>>::empty()) == self.state@);
            assert(state@ == hash_block(self.state@, parse(block@)));
            assert(words(arrays).drop_last() =~= before);
            assert(words(arrays).last() == parse(block@));
            assert(hash_blocks(H0(), words(arrays)) == hash_block(hash_blocks(H0(), before), parse(block@)));
            assert(arrays.map_values(|b: [u8; 64]| b@) =~= self.arrays@.map_values(|b: [u8; 64]| b@).push(block@));
        }
        *self = Compressor { state, arrays: Ghost(arrays) };
    }
}

} // verus!

property! {
    /// sha2 block_api.rs, `finalize_variable_core`: pads the buffered bytes, processes the final one or two message blocks
    /// and writes the message digest to `out`. Called once, after every complete message block has been processed.
    /// `earlier` is a ghost parameter, erased from the compiled code: the message blocks `M(1)` to `M(n)` processed before
    /// this call, in order.
    #[verifier::spinoff_prover]
    impl Sha256VarCore
    fn finalize(&mut self, buffer: &mut BlockBuffer, out: &mut [u8; 32], ghost earlier: Seq<[u8; 64]>)

    on entry {
        "block_len: the block count in self.block_len on entry" => [let block_len = self.block_len],
        "state: `H(n)`: the view of self.state on entry" => [let state = self.state@],
        "message: M, the whole message: the concatenation of earlier followed by the buffered bytes"
            => [let message = joined(earlier.map_values(|b: [u8; 64]| b@)) + buffer.data()],
    }
    on return {
        "written: the view of out, 32 bytes, on return" => [let written = out@],
    }
    requires {
        "block_len_counts_earlier: block_len equals the length of earlier" => [block_len == earlier.len()],
        "state_is_hash_of_earlier: state is the hash value `H(n)` reached from the initial hash value `H(0)` by processing the n message blocks of earlier in order"
            => [state == hash_blocks(H0(), words(earlier))],
        "message_under_2_64_bits: ℓ = 8 * message.len() is less than 2^64, the bound of section 6.2" => [8 * message.len() < 0x1_0000_0000_0000_0000],
    }
    ensures {
        "digest: written is the 256-bit message digest of message: `H_0(N) || … || H_7(N)` of section 6.2.2, as 32 bytes"
            => [written == digest(message)],
    }
    implementation {
        hide(hash_block);
        hide(hash_blocks);
        hide(parse);
        hide(sha256);
        hide(fips_padded);
        hide(big_endian);
        let ghost b0 = *buffer;
        let ghost tail = buffer.data();
        proof { blocks_of_joined(earlier); }
        let bit_len = self.message_length_in_bits(buffer);
        let ghost state0 = self.state;
        let mut compress = Compressor::new(self.state, Ghost(earlier));
        let ghost c0 = compress;
        buffer.len64_padding_be(bit_len, &mut compress, Ghost(self.block_len as int));
        proof {
            use_type_invariant(&compress);
            len64_padding_be_equals_original(b0, *buffer, c0, compress, bit_len, self.block_len as int);
            digest_of_earlier_and_padded_tail(earlier, tail, compress.arrays@);
        }
        self.state = compress.state;

        let ghost H = sha256(joined(earlier.map_values(|b: [u8; 64]| b@)) + tail);
        for i in 0..8
            invariant
                self.state@ == H,
                forall|w: int, k: int| 0 <= w < i && 0 <= k < 4 ==> out[4 * w + k] == #[trigger] bytes_of(H[w])[k],
        {
            out[4 * i..4 * i + 4].copy_from_slice(&self.state[i].to_be_bytes());
        }
        proof { digest_bytes(H, out@); }
    }
}

verus! {

// ===================== Lemmas: the compression function =====================

/// Extensionality of Seq: equal lengths and equal elements at every index imply equality.
proof fn equal_if_equal_everywhere<A>(a: Seq<A>, b: Seq<A>)
    ensures (a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] == b[i]) ==> a == b,
{
    if a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] == b[i] {
        assert(a =~= b);
    }
}

/// Nested addition modulo 2^32 of four words equals their integer sum reduced modulo 2^32.
proof fn add4(p: u32, q: u32, r: u32, s: u32)
    ensures add(add(add(p, q), r), s) == (p + q + r + s) % 0x1_0000_0000,
{
}

/// Nested addition modulo 2^32 of five words equals their integer sum reduced modulo 2^32.
proof fn add5(p: u32, q: u32, r: u32, s: u32, u: u32)
    ensures add(add(add(add(p, q), r), s), u) == (p + q + r + s + u) % 0x1_0000_0000,
{
}

/// vstd's specification of u32::rotate_right, std32::rotate_right, equals ROTR for 0 < n < 32.
proof fn rotate_right_is_ROTR(x: u32, n: u32)
    requires 0 < n < 32,
    ensures std32::rotate_right(x, n) == ROTR(n, x),
{
}

/// vstd's specification of u32::wrapping_add, std32::wrapping_add, equals addition modulo 2^32.
proof fn wrapping_add_is_add(x: u32, y: u32)
    ensures std32::wrapping_add(x, y) == add(x, y),
{
}

/// For 0 <= t < 16, `W(M, t) == M[t]`.
proof fn schedule_start(M: Seq<u32>, t: int)
    requires t < 16,
    ensures W(M, t) == M[t],
{
}

/// RustCrypto's schedule expression for t >= 16 equals `W_t`, by associativity and commutativity of addition modulo
/// 2^32.
proof fn schedule_word(M: Seq<u32>, t: int, w16: u32, w15: u32, w7: u32, w2: u32)
    requires
        16 <= t,
        w16 == W(M, t - 16), w15 == W(M, t - 15), w7 == W(M, t - 7), w2 == W(M, t - 2),
    ensures
        std32::wrapping_add(std32::wrapping_add(std32::wrapping_add(w16,
            std32::rotate_right(w15, 7) ^ std32::rotate_right(w15, 18) ^ (w15 >> 3)), w7),
            std32::rotate_right(w2, 17) ^ std32::rotate_right(w2, 19) ^ (w2 >> 10)) == W(M, t),
{
    rotate_right_is_ROTR(w15, 7);
    rotate_right_is_ROTR(w15, 18);
    rotate_right_is_ROTR(w2, 17);
    rotate_right_is_ROTR(w2, 19);
    let s0 = sigma0(w15);
    let s1 = sigma1(w2);
    wrapping_add_is_add(w16, s0);
    wrapping_add_is_add(add(w16, s0), w7);
    wrapping_add_is_add(add(add(w16, s0), w7), s1);
    add4(w16, s0, w7, s1);
    add4(s1, w7, s0, w16);
}

/// RustCrypto's round expression equals round t (section 6.2.2, step 3, for one t), by associativity and commutativity
/// of addition modulo 2^32.
proof fn code_round(v: Vars, M: Seq<u32>, t: int, w: u32)
    requires w == W(M, t),
    ensures ({
        let s1 = std32::rotate_right(v.e, 6) ^ std32::rotate_right(v.e, 11) ^ std32::rotate_right(v.e, 25);
        let ch = (v.e & v.f) ^ ((!v.e) & v.g);
        let t1 = std32::wrapping_add(std32::wrapping_add(std32::wrapping_add(std32::wrapping_add(s1, ch), K(t)), w), v.h);
        let s0 = std32::rotate_right(v.a, 2) ^ std32::rotate_right(v.a, 13) ^ std32::rotate_right(v.a, 22);
        let maj = (v.a & v.b) ^ (v.a & v.c) ^ (v.b & v.c);
        let t2 = std32::wrapping_add(s0, maj);
        round(v, M, t) == Vars { h: v.g, g: v.f, f: v.e, e: std32::wrapping_add(v.d, t1), d: v.c, c: v.b, b: v.a,
                                 a: std32::wrapping_add(t1, t2) }
    }),
{
    hide(K);
    hide(W);
    rotate_right_is_ROTR(v.e, 6);
    rotate_right_is_ROTR(v.e, 11);
    rotate_right_is_ROTR(v.e, 25);
    rotate_right_is_ROTR(v.a, 2);
    rotate_right_is_ROTR(v.a, 13);
    rotate_right_is_ROTR(v.a, 22);
    let s1 = Sigma1(v.e);
    let ch = Ch(v.e, v.f, v.g);
    let k = K(t);
    wrapping_add_is_add(s1, ch);
    wrapping_add_is_add(add(s1, ch), k);
    wrapping_add_is_add(add(add(s1, ch), k), w);
    wrapping_add_is_add(add(add(add(s1, ch), k), w), v.h);
    add5(s1, ch, k, w, v.h);
    add5(v.h, s1, ch, k, w);
    let t1 = add(add(add(add(v.h, s1), ch), k), w);
    let t2 = add(Sigma0(v.a), Maj(v.a, v.b, v.c));
    wrapping_add_is_add(Sigma0(v.a), Maj(v.a, v.b, v.c));
    wrapping_add_is_add(v.d, t1);
    wrapping_add_is_add(t1, t2);
}

/// Base case of `rounds`: `rounds(v, M, 0) == v`.
proof fn rounds_none(v: Vars, M: Seq<u32>)
    ensures rounds(v, M, 0) == v,
{
}

/// Step case of `rounds`: `rounds(v, M, n + 1) == round(rounds(v, M, n), M, n)` for n >= 0.
proof fn rounds_step(v: Vars, M: Seq<u32>, n: int)
    requires 0 <= n,
    ensures rounds(v, M, n + 1) == round(rounds(v, M, n), M, n),
{
}

/// Section 6.2.2, step 4, with the operands of each addition in RustCrypto's order, by commutativity of addition
/// modulo 2^32.
proof fn last_step(H: Seq<u32>, M: Seq<u32>, v: Vars)
    requires v == rounds(start(H), M, 64),
    ensures hash_block(H, M) == seq![
        std32::wrapping_add(H[0], v.a), std32::wrapping_add(H[1], v.b), std32::wrapping_add(H[2], v.c),
        std32::wrapping_add(H[3], v.d), std32::wrapping_add(H[4], v.e), std32::wrapping_add(H[5], v.f),
        std32::wrapping_add(H[6], v.g), std32::wrapping_add(H[7], v.h)],
{
    hide(rounds);
    assert(hash_block(H, M) =~= seq![
        std32::wrapping_add(H[0], v.a), std32::wrapping_add(H[1], v.b), std32::wrapping_add(H[2], v.c),
        std32::wrapping_add(H[3], v.d), std32::wrapping_add(H[4], v.e), std32::wrapping_add(H[5], v.f),
        std32::wrapping_add(H[6], v.g), std32::wrapping_add(H[7], v.h)]);
}

// ===================== Lemmas: equivalence of the named clauses and the closed forms =====================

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

/// Equivalence lemma: `to_u32s::postcondition` equals the single `ensures` clause, with the expression written out.
proof fn to_u32s_equals_original(block: &[u8; 64], words: [u32; 16])
    ensures to_u32s::postcondition(block, words) == ((words@ == parse(block@))),
{
    if to_u32s::postcondition(block, words) { assert(words@ =~= parse(block@)); }
}

/// Equivalence lemma: `compress_u32::postcondition` equals the single `ensures` clause, with the expression written
/// out.
proof fn compress_u32_equals_original(s0: [u32; 8], s1: [u32; 8], block: [u32; 16])
    ensures compress_u32::postcondition((s0, s1), block) == ((s1@ == hash_block(s0@, block@))),
{
}

/// Equivalence lemma: `compress::postcondition` equals the single `ensures` clause, with the expression written out.
proof fn compress_equals_original(s0: [u32; 8], s1: [u32; 8], blocks: &[[u8; 64]])
    ensures compress::postcondition((s0, s1), blocks) == ((s1@ == hash_blocks(s0@, words(blocks@)))),
{
}

/// Equivalence lemma for the precondition and the postcondition of `message_length_in_bits`. Both arguments are shared
/// references, so their values on entry and on return are equal.
proof fn message_length_in_bits_equals_original(core: Sha256VarCore, buffer: &BlockBuffer, bit_len: u64)
    ensures
        message_length_in_bits::precondition(core, buffer) == ((message_bits(core.block_len as int, buffer.data().len() as int) < 0x1_0000_0000_0000_0000)),
        message_length_in_bits::postcondition((core, core), buffer, bit_len) == ((bit_len == message_bits(core.block_len as int, buffer.data().len() as int))),
{
}

// ===================== Lemmas: from the padded blocks to the digest =====================

/// Parsing after concatenation: for 64-byte blocks, `joined` has 64 bytes per block and `blocks_of(joined(..))` is
/// `parse` applied to each block.
proof fn blocks_of_joined(blocks: Seq<[u8; 64]>)
    ensures
        joined(blocks.map_values(|b: [u8; 64]| b@)).len() == 64 * blocks.len(),
        blocks_of(joined(blocks.map_values(|b: [u8; 64]| b@))) == words(blocks),
    decreases blocks.len(),
{
    hide(parse);
    let bytes = blocks.map_values(|b: [u8; 64]| b@);
    if blocks.len() == 0 {
        assert(blocks_of(joined(bytes)) =~= words(blocks));
    } else {
        let rest = blocks.drop_last();
        blocks_of_joined(rest);
        assert(bytes.drop_last() =~= rest.map_values(|b: [u8; 64]| b@));
        let x = joined(bytes.drop_last());
        let y = bytes.last();
        assert(joined(bytes) == x + y);
        assert forall|i: int| 0 <= i < blocks.len() implies
            #[trigger] blocks_of(x + y)[i] == words(blocks)[i] by {
            if i < blocks.len() - 1 {
                assert((x + y).subrange(64 * i, 64 * i + 64) =~= x.subrange(64 * i, 64 * i + 64));
                assert(blocks_of(x)[i] == words(rest)[i]);
            } else {
                assert((x + y).subrange(64 * i, 64 * i + 64) =~= y);
            }
        }
        assert(blocks_of(joined(bytes)) =~= words(blocks));
    }
}

/// If the concatenation of `blocks` is `message` padded as section 5.1.1 specifies, then processing `blocks` in order
/// from the initial hash value `H(0)` gives the final hash value `H(N)` of `message`.
pub proof fn hash_of_padded_blocks_is_sha256(message: Seq<u8>, blocks: Seq<[u8; 64]>)
    requires joined(blocks.map_values(|b: [u8; 64]| b@)) == fips_padded(message, 8 * message.len() as int),
    ensures hash_blocks(H0(), words(blocks)) == sha256(message),
{
    hide(hash_block);
    hide(parse);
    blocks_of_joined(blocks);
}

/// `hash_blocks` over `A + B` equals `hash_blocks` over B from the hash value of A.
proof fn hash_blocks_append(H: Seq<u32>, A: Seq<Seq<u32>>, B: Seq<Seq<u32>>)
    ensures hash_blocks(hash_blocks(H, A), B) == hash_blocks(H, A + B),
    decreases B.len(),
{
    hide(hash_block);
    if B.len() == 0 {
        assert(A + B =~= A);
    } else {
        hash_blocks_append(H, A, B.drop_last());
        assert((A + B).drop_last() =~= A + B.drop_last());
        assert((A + B).last() == B.last());
    }
}

/// `joined` distributes over concatenation: `joined(A + B) == joined(A) + joined(B)`.
proof fn joined_append(A: Seq<Seq<u8>>, B: Seq<Seq<u8>>)
    ensures joined(A + B) == joined(A) + joined(B),
    decreases B.len(),
{
    if B.len() == 0 {
        assert(A + B =~= A);
        assert(joined(A) + joined(B) =~= joined(A));
    } else {
        joined_append(A, B.drop_last());
        assert((A + B).drop_last() =~= A + B.drop_last());
        assert((A + B).last() == B.last());
        assert(joined(A) + joined(B.drop_last()) + B.last() =~= joined(A) + (joined(B.drop_last()) + B.last()));
    }
}

/// Prepending whole 64-byte blocks does not change the padding bytes, for a fixed bit length.
proof fn padding_after_whole_blocks(earlier: Seq<u8>, tail: Seq<u8>, bits: int)
    requires earlier.len() % 64 == 0,
    ensures earlier + fips_padded(tail, bits) == fips_padded(earlier + tail, bits),
{
    assert(fewest_zeros(tail.len() as int) == fewest_zeros((earlier + tail).len() as int));
    assert(earlier + fips_padded(tail, bits) =~= fips_padded(earlier + tail, bits));
}

/// `earlier` is the message blocks processed before finalization, and `last` the blocks `len64_padding_be` passes to
/// `compress`. If the concatenation of `last` is `tail` padded as section 5.1.1 specifies with ℓ the length of the
/// whole message, then processing `earlier` and then `last` from `H(0)` gives the final hash value `H(N)` of the
/// message `earlier` followed by `tail`.
pub proof fn hash_of_earlier_and_last_is_sha256(earlier: Seq<[u8; 64]>, tail: Seq<u8>, last: Seq<[u8; 64]>)
    requires
        joined(last.map_values(|b: [u8; 64]| b@)) == fips_padded(tail, message_bits(earlier.len() as int, tail.len() as int)),
    ensures
        hash_blocks(hash_blocks(H0(), words(earlier)), words(last))
            == sha256(joined(earlier.map_values(|b: [u8; 64]| b@)) + tail),
{
    hide(hash_block);
    hide(parse);
    let E = earlier.map_values(|b: [u8; 64]| b@);
    let L = last.map_values(|b: [u8; 64]| b@);
    let message = joined(E) + tail;
    blocks_of_joined(earlier);
    let bits = message_bits(earlier.len() as int, tail.len() as int);
    assert(bits == 8 * message.len() as int);
    padding_after_whole_blocks(joined(E), tail, bits);
    joined_append(E, L);
    assert((earlier + last).map_values(|b: [u8; 64]| b@) =~= E + L);
    hash_of_padded_blocks_is_sha256(message, earlier + last);
    assert(words(earlier + last) =~= words(earlier) + words(last));
    hash_blocks_append(H0(), words(earlier), words(last));
}

/// If `arrays` is `earlier` followed by blocks whose concatenation is `tail` padded as section 5.1.1 specifies, then
/// processing `arrays` from `H(0)` gives the final hash value `H(N)` of the message `earlier` followed by `tail`.
proof fn digest_of_earlier_and_padded_tail(earlier: Seq<[u8; 64]>, tail: Seq<u8>, arrays: Seq<[u8; 64]>)
    requires
        arrays.len() >= earlier.len(),
        arrays.map_values(|b: [u8; 64]| b@).take(earlier.len() as int) == earlier.map_values(|b: [u8; 64]| b@),
        joined(arrays.map_values(|b: [u8; 64]| b@).skip(earlier.len() as int))
            == fips_padded(tail, message_bits(earlier.len() as int, tail.len() as int)),
    ensures
        hash_blocks(H0(), words(arrays)) == sha256(joined(earlier.map_values(|b: [u8; 64]| b@)) + tail),
{
    hide(hash_block);
    hide(parse);
    hide(sha256);
    hide(fips_padded);
    let last = arrays.skip(earlier.len() as int);
    let A = arrays.take(earlier.len() as int);
    assert(last.map_values(|b: [u8; 64]| b@) =~= arrays.map_values(|b: [u8; 64]| b@).skip(earlier.len() as int));
    assert(A.map_values(|b: [u8; 64]| b@) =~= arrays.map_values(|b: [u8; 64]| b@).take(earlier.len() as int));
    hash_of_earlier_and_last_is_sha256(earlier, tail, last);
    assert forall|i: int| 0 <= i < earlier.len() implies #[trigger] words(A)[i] == words(earlier)[i] by {
        assert(A.map_values(|b: [u8; 64]| b@)[i] == earlier.map_values(|b: [u8; 64]| b@)[i]);
    }
    assert(words(A) =~= words(earlier));
    assert(words(arrays) =~= words(A) + words(last));
    hash_blocks_append(H0(), words(earlier), words(last));
}

/// 32 bytes that are the big-endian encodings of H[0] to H[7], in order, equal the concatenation H0 || ... || H7.
proof fn digest_bytes(H: Seq<u32>, out: Seq<u8>)
    ensures
        (out.len() == 32 && forall|w: int, k: int| 0 <= w < 8 && 0 <= k < 4 ==> out[4 * w + k] == #[trigger] bytes_of(H[w])[k])
            ==> out == bytes_of(H[0]) + bytes_of(H[1]) + bytes_of(H[2]) + bytes_of(H[3])
                + bytes_of(H[4]) + bytes_of(H[5]) + bytes_of(H[6]) + bytes_of(H[7]),
{
    let d = bytes_of(H[0]) + bytes_of(H[1]) + bytes_of(H[2]) + bytes_of(H[3])
        + bytes_of(H[4]) + bytes_of(H[5]) + bytes_of(H[6]) + bytes_of(H[7]);
    if out.len() == 32 && forall|w: int, k: int| 0 <= w < 8 && 0 <= k < 4 ==> out[4 * w + k] == #[trigger] bytes_of(H[w])[k] {
        assert forall|j: int| 0 <= j < 32 implies out[j] == d[j] by {
            let (w, k) = (j / 4, j % 4);
            assert(j == 4 * w + k);
            assert(out[4 * w + k] == bytes_of(H[w])[k]);
        }
        assert(out =~= d);
    }
}

} // verus!
