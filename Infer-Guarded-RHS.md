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

Infer rule:

IE |- e : A => e' |> B
----------------------
IE |- e : A => e' <| B

The Refl rule:

----------------------
IE |- e : A => e |> A

The Next rule:

      IE |- e : A => e' <| A' 
---------------------------------
IE |- e : A => Next e' <| Later' A'

The LambdaKappa rule:

     IE |- e : A => e' <| B
----------------------------------------------
IE |- e : A => LambdaClock e' <| ForallClocks B

The Apply rule:

  IE |- e : A => e' <| B
----------------------------
IE |- e : A => applyClock e' <| B

The phi rule:

IE |- e =phi= e'      IE |- e' : A'
------------------------------------
      IE |- e : A => e' |> A'

The forall proj rule:

IE |- f : (a : A) -> B   IE |- Pi(f) |-> (guarded_f, forall_f)   
   IE |- forall_f : (a' : ForallKappa A') -> ForallKappa B'
               IE |- x : A => y <| ForallKappa A'
---------------------------------------------------------------
    IE |- f x : B[x/a] => forall_f y |> ForallKappa B'[y/a']

The guarded proj rule:

IE |- f : (a : A) -> B   IE |- Pi(f) |-> (guarded_f, forall_f)   
            IE |- guarded_f : (a' : A') -> B'
            IE |- x : A => y <| ForallKappa A'
---------------------------------------------------------------
        IE |- f x : B[x/a] => guarded_f y |> B'[y/a']

The App rule:

IE |- f : (x : A) -> B => g |> (y : A') -> B'   IE |- x : A => y <| A'
------------------------------------------------------------
               IE |- f x : B[x/a] => g y |> B'[y/a']

The Later App rule:

IE |- f : A -> B => g |> Later n (A' -> B')  IE |- x : A => y <| Later n A'
--------------------------------------------------------------------------- n >= 1
              IE |- f x : B => laterApp n g y |> Later n B'

The Lambda rule:

iota; Psi; phi, (a, guarded_a); Delta; Pi; Gamma, (a : A), (guarded_a : A') |- e : B => e' <| B'
------------------------------------------------------------------------------------------------
         IE |- \(a : A). e : (x : A) -> B => \(guarded_a : A'). e <| (x : A') -> B'

Note: Mangler måske IE |- A =phi= A' ?

The Let rule:

IE |- e : A => e' <| A'       IE |- guarded_x : A'
iota; Psi; phi, (x, guarded_x); Delta; Pi; Gamma, (x : A), (guarded_x : A') |- b : B[e/x] => b' <| B'[e'/guarded_x]
--------------------------------------------------------------------------------------------------------------
IE |- let x |-> e : A in b : B[e/x] => let guarded_x |-> e' : A' in b' : B'[e'/guarded_x]

Note: I rapport skriver vi B i stedet for B'. Må være en fejl.

The Rec rule:

      IE |- rec : Later' A
---------------------------------
IE |- iota : A => rec |> Later' A'

```

***