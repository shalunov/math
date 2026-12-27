import J223Raw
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
variable {S₀ L R q e : M.obj}

def rawLaw (M : Model.{u}) (J L R q e : M.obj) :=
  pick M.empty (fun W => ∀ B, M.mem B W ↔ M.sub B (tupleBound M J) ∧
    Typical M M.omega (fun t => M.mem (rawVector M J L R q e t) B))

theorem rawD {t : Γ → M.obj} (J L R q e : M.obj) (u : V A t) :
    V A (fun x => rawVector M J L R q e (t x)) := by
  apply V.pick (r:=fun x => ArrayOf M J
    (fun j => Raw M (read M R j) (copy M L q (slot M e j) (t x)))) (V.const _)
  unfold ArrayOf Raw slot
  cp223

theorem rawLaw_spec (M : Model.{u}) (J L R q e B : M.obj) :
    M.mem B (rawLaw M J L R q e) ↔ M.sub B (tupleBound M J) ∧
      Typical M M.omega (fun t => M.mem (rawVector M J L R q e t) B) := by
  obtain ⟨W,h⟩ := sep (M.power (tupleBound M J)) (p:=fun b =>
      Typical M M.omega (fun t => M.mem (rawVector M J L R q e t) b)) (by
    exact d_typical (R:=fun b t => M.mem (rawVector M J L R q e t) b) (V.const _)
      ((rawD J L R q e (V.last (base M))).mem (V.root M).up))
  have k : ∀ b, M.mem b W ↔ M.sub b (tupleBound M J) ∧
      Typical M M.omega (fun t => M.mem (rawVector M J L R q e t) b) :=
    fun b => (h _).trans (and_congr_left (fun _ => M.power_spec _ _))
  rw [rawLaw,pick_spec k (fun _ y => M.ext _ _ fun x => (y x).trans (k x).symm)]
  exact k _

theorem rawTyped (M : Model.{u}) (J L R q e t : M.obj) :
    DegreesAt M J (rawVector M J L R q e t) := by
  refine ⟨canonical (f:=fun j => Raw M (read M R j) (copy M L q (slot M e j) t))
    (by unfold Raw slot; cp223),?_⟩
  intro j hj
  rw [array_read (rawSpec _ _ _ _ _ _ _) hj]
  exact ⟨_,rfl⟩

theorem joint_eq (f : Family M I J H) :
    JointWith M I J a H L R q e ↔ law M I J a H = rawLaw M J L R q e := by
  constructor
  · intro h
    apply M.ext
    intro b
    rw [law_spec,LawSet,rawLaw_spec,h b]
  intro h b
  obtain ⟨A,k⟩ := sep (tupleBound M J) (p:=fun z => M.mem z b) (by fo)
  rw [← test_law f a k,h,rawLaw_spec,
    and_iff_right (show M.sub A (tupleBound M J) from fun z m => ((k z).mp m).1)]
  exact typical_congr fun t _ => (k _).trans (and_iff_right (tuple_bound (rawTyped _ _ _ _ _ _ _)))

theorem literal_equality (ad : AD M) (sec : Sections M) (zero : ZeroOne M)
    (c : CountableIn M I) (f : Family M I J H) (s : Supports M I J a H S₀)
    {L' R' q' e' : M.obj}
    (l : Lift M I J a H L R) (l' : Lift M I J a H L' R')
    (hq : Emb M L q) (hq' : Emb M L' q') (he : Emb M J e) (he' : Emb M J e') :
    rawLaw M J L R q e = rawLaw M J L' R' q' e' := by
  apply M.ext
  intro b
  rw [rawLaw_spec,rawLaw_spec,two_lifts ad sec zero c f s l l' hq hq' he he' b]

theorem raw_zero_one (ad : AD M) (sec : Sections M) (zero : ZeroOne M)
    (c : CountableIn M I) (f : Family M I J H) (s : Supports M I J a H S₀)
    (l : Lift M I J a H L R) (hq : Emb M L q) (he : Emb M J e) (B : M.obj) :
    Typical M M.omega (fun t => M.mem (rawVector M J L R q e t) B) ∨
    Null M M.omega (fun t => M.mem (rawVector M J L R q e t) B) := by
  obtain ⟨p,hp⟩ := c
  let P : Plan M := ⟨I,J,p,e,a,H,S₀,L,q,e,R,hp,he,hq,he,f,s,l⟩
  rcases product_zero_one zero I J a H p e B with v|v
  · exact .inl ((P.uniqueness ad sec zero B).mp v)
  have t := P.transfer ad sec zero (fun z => ¬ M.mem z B)
    ((P.productD (V.root M)).mem (V.const B)).neg (v.subset fun _ _ y => byContradiction y)
  exact .inr (Null.subset t (fun _ _ k h => h k))

end IU223FO.Path
