import J223Closed
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Path
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
namespace Plan
variable (P : Plan M)

theorem productD {t : Γ → M.obj} (u : V A t) :
    V A (fun x => product M P.I P.J P.a P.H P.p P.e (t x)) := by
  apply V.pick (r:=fun x => ArrayOf M P.J
    (fun j => Output M P.I P.a (read M P.H j)
      (copy M P.I P.p (slot M P.e j) (t x)))) (V.const _)
  unfold ArrayOf Output slot
  cp223

theorem transfer (ad : AD M) (sec : Sections M) (zero : ZeroOne M)
    (Q : M.obj → Prop)
    (d : D (base M) (fun t => Q (product M P.I P.J P.a P.H P.p P.e t)))
    (h : Typical M M.omega (fun t => Q (product M P.I P.J P.a P.H P.p P.e t))) :
    Typical M M.omega (fun t => Q (rawVector M P.J P.L P.R P.q P.e' t)) := by
  let G := fun t => ∀ j, M.mem j P.J → P.clean j t
  have e : D (base M) G := by
    unfold G clean Stable Exact X row Output suppAt tag slot; cp223
  obtain ⟨E,b⟩ := event_set M.omega (d.and e)
  have s : Typical M M.omega (fun r => M.mem r E) :=
    (typical_pair h (P.clean_all ad sec)).imp fun t ht k => (b _).mpr ⟨ht,k⟩
  obtain ⟨K,c,g,u⟩ := closed_inside ad s
  have k : P.regular K := fun z hz => ((b _).mp (u _ hz)).2.2
  obtain ⟨v,l⟩ := P.live_start sec g
  apply (P.all_tests ad sec zero k v).imp
  intro t _ q
  obtain ⟨z,hz,a⟩ := P.readback k q l c
  have eq : product M P.I P.J P.a P.H P.p P.e z = rawVector M P.J P.L P.R P.q P.e' t := by
    apply array_eq (product_spec _ _ _ _ _ _ _ _) (rawSpec _ _ _ _ _ _ _)
    intro j hj
    have y := a _ hj
    unfold signal at y
    rw [P.local_index hj] at y
    exact y
  rw [← eq]
  exact ((b _).mp (u _ hz)).2.1

theorem uniqueness (ad : AD M) (sec : Sections M) (zero : ZeroOne M) (B : M.obj) :
    Typical M M.omega (fun t => M.mem (product M P.I P.J P.a P.H P.p P.e t) B) ↔
    Typical M M.omega (fun t => M.mem (rawVector M P.J P.L P.R P.q P.e' t) B) := by
  have d := (P.productD (V.root M)).mem (V.const B)
  refine ⟨P.transfer ad sec zero (fun z => M.mem z B) d,?_⟩
  intro h
  rcases product_zero_one zero P.I P.J P.a P.H P.p P.e B with t|t
  · exact t
  have f := P.transfer ad sec zero (fun z => ¬ M.mem z B) d.neg
    (t.subset fun _ _ y => byContradiction y)
  obtain ⟨_,_,v,b⟩ := witness (countable_omega M) (typical_pair h f)
  exact (b v).elim

end Plan

variable {S₀ L R p q e e' : M.obj}

/-- Countably many simultaneous replacements on the full degree event,
with no equality on a common sample or finite-change condition. -/
theorem countable_lifts (ad : AD M) (sec : Sections M) (zero : ZeroOne M)
    (f : Family M I J H) (s : Supports M I J a H S₀)
    (l : Lift M I J a H L R) (hp : Emb M I p) (hq : Emb M L q)
    (he : Emb M J e) (he' : Emb M J e') (B : M.obj) :
    Typical M M.omega (fun t => M.mem (product M I J a H p e t) B) ↔
    Typical M M.omega (fun t => M.mem (rawVector M J L R q e' t) B) :=
  Plan.uniqueness ⟨I,J,p,e,a,H,S₀,L,q,e',R,hp,he,hq,he',f,s,l⟩ ad sec zero B

theorem two_lifts (ad : AD M) (sec : Sections M) (zero : ZeroOne M)
    (c : CountableIn M I) (f : Family M I J H) (s : Supports M I J a H S₀)
    {L' R' q' : M.obj}
    (l : Lift M I J a H L R) (l' : Lift M I J a H L' R')
    (hq : Emb M L q) (hq' : Emb M L' q') (he : Emb M J e) (he' : Emb M J e') (B : M.obj) :
    Typical M M.omega (fun t => M.mem (rawVector M J L R q e t) B) ↔
    Typical M M.omega (fun t => M.mem (rawVector M J L' R' q' e' t) B) := by
  obtain ⟨p,hp⟩ := c
  exact (countable_lifts ad sec zero f s l hp hq he he B).symm.trans
    (countable_lifts ad sec zero f s l' hp hq' he he' B)

theorem arbitrary_joint (ad : AD M) (sec : Sections M) (zero : ZeroOne M)
    (c : CountableIn M I) (f : Family M I J H) (s : Supports M I J a H S₀)
    (l : Lift M I J a H L R) (hq : Emb M L q) (he : Emb M J e) :
    JointWith M I J a H L R q e ↔ JointLaw M I J a H := by
  refine ⟨fun h p v hp hv B => (h B).trans
    (countable_lifts ad sec zero f s l hp hq hv he B).symm,?_⟩
  obtain ⟨p,hp⟩ := c
  exact fun h B => (h p e hp he B).trans (countable_lifts ad sec zero f s l hp hq he he B)

end IU223FO.Path
