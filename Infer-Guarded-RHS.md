```
causal repeat : (a : Type) -> a -> Stream a
repeat a n = (::) a n (repeat a n)

grepeat : (a : Type) -> Forall(a -> gStream a)
grepeat a = LambdaKappa fixk(\rec, n => grepeat' a rec n)

grepeat' : (a : Type) -> Later' (a -> gStream a) -> a -> gStream a
grepeat' a rec n = StreamCons a n (laterApp rec (Next n))
```

***


Inference Rules:
```
Check: <| 
Infer: |>
Mapsto: |->

* means unsure

Infer rule:

IE |- e : A => e' |> B
----------------------
IE |- e : A => e' <| B

The Refl rule:

----------------------
IE |- e : A => e |> A

The Next rule:

IE |- e : A => e' <| A 
---------------------------------
IE |- e : A => Next e' <| Later A

The LambdaKappa rule:

IE |- e : A => e' <| B
----------------------------------
IE |- e : A => LambdaKappa e' <| ForallKappa B

The Apply rule:

IE |- e : A => e' <| B
----------------------------
IE |- e : A => apply e' <| B

The phi rule:

IE |- e =phi= e'      IE |- e' |>* A'
------------------------------------
IE |- e : A => e' |> A'

The forall proj rule:

IE |- f : (a : A) -> B   IE |- Pi(f) |-> (guarded_f, forall_f)   
IE |- forall_f : (a' : ForallKappa A') -> ForallKappa B'
IE |- x : A => y <| ForallKappa A'
---------------------------------------------------------------
IE |- f x : B[x/a] => forall_f y <| [y/a']

```

***