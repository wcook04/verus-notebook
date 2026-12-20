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
