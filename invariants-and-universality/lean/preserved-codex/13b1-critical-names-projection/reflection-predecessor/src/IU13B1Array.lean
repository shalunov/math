import IU13B1MeasureRows
import IU13B1ColumnReflect

/-! Name a full final array of bits using its actual quotient name.
The ground row is indexed by a stage and a condition. -/
namespace IU13B1.Names
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU16410.ZFCModel.Columns13B1
open IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)

theorem flatten_bits {F : ZFCModel.{0}} (e : Inclusion M F) {I : M.obj}
    (h : M.Product M.omegaOne M.omega I) {Z : F.obj}
    (z : output F (e.j M.omegaTwo) (e.j M.omegaOne) F.omega Z) :
    ∃ R, ∀ b, M.mem b M.omegaTwo → ∀ i, M.mem i M.omegaOne → ∀ n, M.mem n M.omega →
      (F.mem (e.j n) (row F Z (e.j b) (e.j i)) ↔
        F.atPair R (e.j b) (e.j (M.ordered i n))) := by
  obtain ⟨R,r⟩ := F.relate (e.j M.omegaTwo) (e.j I) (F.env Z)
    (fun s => ∃ i n x, s 1 = F.ordered i n ∧ entry F (s 2) (s 0) i x ∧ F.mem n x)
    (by unfold entry; int16410)
  refine ⟨R,?_⟩
  intro b hb i hi n hn
  have b' := (e.mem _ _).mpr hb
  have i' := (e.mem _ _).mpr hi
  have p := (e.mem _ _).mpr ((product_entry h _ _).mpr ⟨hi,hn⟩)
  rw [r.2 _ _ b' p,e.ordered]
  constructor
  · intro u
    exact ⟨_,_,_,rfl,(entry_iff z).mpr ⟨b',i',rfl⟩,u⟩
  · rintro ⟨j,t,x,s,c,q⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := F) s
    obtain ⟨_,_,rfl⟩ := (entry_iff z).mp c
    exact q

theorem transpose {I : M.obj} (U : M.obj) (D : M.obj) (h : M.Product I A.carrier U) :
    ∃ N, M.Map N M.omegaTwo (M.power U) ∧
      ∀ b, M.mem b M.omegaTwo → ∀ v, M.mem v I → ∀ p, M.mem p A.carrier →
        (M.atPair (M.app N b) v p ↔ M.atPair D (M.ordered b p) v) := by
  obtain ⟨R,t⟩ := M.relate M.omegaTwo U (M.env D)
    (fun s => ∃ v p w, s 1 = M.ordered v p ∧ w = M.ordered (s 0) p ∧ M.atPair (s 2) w v)
    (by int16410)
  obtain ⟨N,m,r⟩ := M.sections M.omegaTwo U R
  refine ⟨N,m,?_⟩
  intro b hb v hv p hp
  have vu := (product_entry h _ _).mpr ⟨hv,hp⟩
  unfold Sets.atPair
  rw [r b hb _ vu,t.2 _ _ hb vu]
  constructor
  · rintro ⟨u,q,w,s,rfl,k⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) s
    exact k
  · exact fun e => ⟨_,_,_,rfl,rfl,e⟩

end IU13B1.Names
