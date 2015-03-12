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


```

***