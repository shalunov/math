import IU891UniformEvents

/-! Intersect the admissible last section with the selector's success
    section at the same tag. Neither the tag nor the prefix changes. -/
open IU823FO IU881 Classical
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_decode
  decode decode_encode binary_iff vEncode vDecode)
open IU.SmallTests (MapTo Get Sub BorelSet Probability Large Child Miss Small PowerOf)
open IU821FO (AllOpen Dense Borel Rel)
open IU891.Ordered
open IU891.RandomSection (eval eval_rel)
noncomputable section
namespace IU891.Timed.Uniform
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {X Y U P O A B R L H F G x y z b c s t p q e a μ : M.obj}
variable {n i k m : N M} {W T : Word M} {u v r C E : Real M}
variable {Γ : Type u} {Δ : Ctx M Γ} {f g h : Γ → M.obj} {d j : Γ → N M}

theorem small_pair (ad : AD M) (hm : IU822Internal.fairCoin μ)
    (tag : q = μ ∨ q = M.empty)
    (a : Small q A (bits M) M.omega) (b : Small q B (bits M) M.omega) :
    ∃ e, Small q e (bits M) M.omega ∧ M.sub A e ∧ M.sub B e := by
  have tag' : IU.SmallTests.EmptySet q ∨ Probability q (bits M) M.omega := by
    rcases tag with rfl|rfl
    · exact .inr (as_probability (graph_cantor M) hm.1)
    · exact .inl M.empty_spec
  have closed := IU892Transfer.closes_tag (zf M) (omega M) (timed_ad M ad)
    (graph_cantor M) tag'
  let f := fun j => if j = M.empty then A else B
  have d : V (base M) f := V.ite ((V.root M).eq (V.const _)) (V.const _) (V.const _)
  let F := graphOn M M.omega f
  have g : MapTo F M.omega (M.pair A B) := map_iff.mpr
    (maps_graph d (fun j _ => (M.pair_spec _ _ _).mpr (by unfold f; split <;> simp)))
  have each (j t : M.obj) (r : Get F j t) : Small q t (bits M) M.omega := by
    rcases (M.pair_spec A B t).mp (g.range r) with rfl|rfl
    · exact a
    · exact b
  obtain ⟨e,h,inc⟩ := closed F g.1 each
  have occurs (j : N M) : Get F j.v (f j.v) :=
    get_iff.mpr ((mem_graph _ d _).mpr ⟨_,j.ok,rfl⟩)
  have one : (1 : N M).v ≠ M.empty := fun l => sn 0 (N.ext l)
  exact ⟨e,h,inc _ _ (show Get F (0 : N M).v A by
    simpa only [f,show (0 : N M).v = M.empty from rfl,ite_true] using occurs 0),
    inc _ _ (show Get F (1 : N M).v B by simpa only [f,ite_eq_right one] using occurs 1)⟩

theorem last_code (ad : AD M) (hm : IU822Internal.fairCoin μ)
    (hx : MapTo x i.v (bits M)) (h : TotalOn (S i) A R)
    (step : IU.SmallTests.Step (schedule W n μ) A x i.v (bits M) M.omega) :
    ∃ c, M.mem c (codes M) ∧ IU.SmallTests.Step (schedule W n μ)
      (event A R i c) x i.v (bits M) M.omega := by
  obtain ⟨q,b,atq,miss,small⟩ := step
  have tag : q = μ ∨ q = M.empty := by
    rw [(schedule_read.mp atq).2]; split <;> simp
  obtain ⟨C,e,bc,se,use⟩ := row_code ad hm tag hx h
  obtain ⟨u,su,bu,eu⟩ := small_pair ad hm tag small se
  obtain ⟨a,ma⟩ := (zf M).miss (event A R i (encode C)) x i.v (bits M)
  refine ⟨encode C,code_mem.mpr ⟨bit_mem C,by rwa [decode_encode]⟩,
    q,a,atq,ma,su.down ?_⟩
  intro y hy
  obtain ⟨t,no⟩ := (ma y).mp hy
  have bit : M.mem y (bits M) := t
  by_contra outside
  have ne : ¬ M.mem y e := fun he => outside (eu y he)
  have good : ∃ z, Child z x i.v y (bits M) ∧ M.mem z A := by
    by_contra fail
    exact outside (bu y ((miss y).mpr ⟨t,fail⟩))
  obtain ⟨z,hz,za⟩ := good
  obtain ⟨_,_,eq,_,last⟩ := child_data hx hz
  apply no
  refine ⟨z,hz,(event_mem (z:=z) (i:=i) (c:=encode C) (A:=A) (R:=R)).mpr ⟨za,?_⟩⟩
  rw [last,eq]
  rw [eq] at za
  obtain ⟨v,rfl⟩ := binary_iff.mp ((bits_spec _).mp bit)
  exact use v ne za

end IU891.Timed.Uniform
