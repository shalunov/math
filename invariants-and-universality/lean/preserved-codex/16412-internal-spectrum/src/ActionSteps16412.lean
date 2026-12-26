import UnionActions16412

/-! At each countable ordinal, extend the union to include one more group
element. Choose these steps from a single internal relation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {G P : GroupCode M} {U X Y Z R i r I A B : M.obj}

theorem Closed.next (h : Closed P X Y U) (s : Symmetric P)
    (hs : Stages G P U Z R i) (hi : M.mem i M.omegaOne) (hr : Prefix M Z R i r)
    {x} (hx : M.mem x G.carrier) :
    ∃ b, Admissible G P U b ∧ M.sub r b ∧ ∃ y, M.atPair b x y := by
  by_cases ne : ∃ p, M.mem p r
  · obtain ⟨A,a,v,la⟩ := union_action (hs.common (ord_mem (M := M) M.laws.omegaOne_spec.1.1 hi) hr) ne
    have small := trans (M := M) la (hs.size hi hr)
    let D := M.sUnion (M.pair A (M.singleton x))
    have ld := union_bound (M := M) (omega_inf M) small (singleton_bound (M := M) (omega_inf M) x)
    have sub : M.sub D G.carrier := by
      intro z hz
      rcases (NameProof.insert_spec (M := M) _ _ _).mp hz with e|e
      · exact a.sub.1 _ e
      · exact e.symm ▸ hx
    obtain ⟨B,hb,d,lb⟩ := generated_small G sub ld
    have le : M.sub A B := fun _ m => d _ ((NameProof.insert_spec (M := M) _ _ _).mpr (.inl m))
    have mx := d x ((NameProof.insert_spec (M := M) _ _ _).mpr (.inr rfl))
    obtain ⟨q,g,lg⟩ := a.extend s hb lb le
    have eq (z) (hz : M.mem z A) : M.app q z = M.app r z :=
      map_at g.graph (lg _ (a.graph.2 _ hz).2)
    obtain ⟨b,t,u,e⟩ := h.realize s g lb A (by
      intro z hz
      rw [eq _ hz]
      exact v _ _ (a.graph.2 _ hz).2)
    exact ⟨b,⟨B,t,lb,u⟩,map_sub a.graph t.graph le
      (fun _ hz => ((e _ (le _ hz) hz).trans (eq _ hz)).symm),_,(t.graph.2 _ mx).2⟩
  · have sub : M.sub (M.singleton x) G.carrier := by
      intro z hz
      rcases (M.laws.pair_spec _ _ _).mp hz with rfl|rfl <;> exact hx
    obtain ⟨B,hb,d,lb⟩ := generated_small G sub (singleton_bound (M := M) (omega_inf M) x)
    have mx := d x ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
    obtain ⟨q,g⟩ := regular_action s hb lb
    obtain ⟨b,t,u,_⟩ := h.realize s g lb M.empty (fun _ hz => (M.laws.empty_spec _ hz).elim)
    exact ⟨b,⟨B,t,lb,u⟩,fun _ hz => (ne ⟨_,hz⟩).elim,_,(t.graph.2 _ mx).2⟩

def Accepts (N : ZFCModel.{u}) (f d b : N.obj) :=
  ∃ i a x y, d = N.ordered i a ∧ N.sub a b ∧ N.atPair f i x ∧ N.atPair b x y

theorem choose_steps (N : ZFCModel.{u}) (Z S f : N.obj) :
    ∃ R, ∀ i, N.mem i N.omegaOne → ∀ a, Prefix N Z R i a →
      (∃ b, N.mem b S ∧ Accepts N f (N.ordered i a) b) →
      ∃ b, N.mem b S ∧ Accepts N f (N.ordered i a) b ∧
        ∀ z, N.mem z Z → (N.atPair R i z ↔ N.mem z b) := by
  obtain ⟨D,hD⟩ := N.cartesian N.omegaOne (N.power Z)
  obtain ⟨V,hV⟩ := N.cut D (push S (N.env f))
    (fun t => ∃ b, N.mem b (t 1) ∧ Accepts N (t 2) (t 0) b) (by unfold Accepts; sets16410)
  obtain ⟨t,ht⟩ := N.relate V S (N.env f)
    (fun t => Accepts N (t 2) (t 0) (t 1)) (by unfold Accepts; sets16410)
  change N.Rel V S t (Accepts N f) at ht
  obtain ⟨g,hg,eg⟩ := select ht fun _ h => ((hV _).mp h).2
  obtain ⟨u,hu⟩ := N.relate D Z (N.env g)
    (fun t => ∃ b, N.atPair (t 2) (t 0) b ∧ N.mem (t 1) b) (by sets16410)
  change N.Rel D Z u (fun d z => ∃ b, N.atPair g d b ∧ N.mem z b) at hu
  obtain ⟨R,hR⟩ := recursive_rows (M := N) N.laws.omegaOne_spec.1.1 Z u
  refine ⟨R,?_⟩
  intro i hi a ha e
  have md := (hD _).mpr ⟨i,a,hi,(N.laws.power_spec _ _).mpr ha.sub,rfl⟩
  have mv := (hV _).mpr ⟨md,e⟩
  refine ⟨_,(hg.2 _ mv).1,eg _ mv,?_⟩
  intro z hz
  obtain ⟨b,hb,q⟩ := hR _ hi
  obtain rfl := ha.unique hb
  rw [q _ hz]
  constructor
  · intro he
    obtain ⟨w,hw,m⟩ := (hu.2 _ _ md hz).mp (at_mul he)
    rw [map_at hg hw]
    exact m
  · intro m
    exact ⟨_,rfl,(hu.2 _ _ md hz).mpr ⟨_,(hg.2 _ mv).2,m⟩⟩

end IU16410.Spectrum
