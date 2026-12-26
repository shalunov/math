import IU1772Interpret
/-! Every extension subset is read from a ground table. The reading map itself belongs to the extension and is onto its internal power object. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative
open IUActualGroundForcing ZFSet
variable {M : ZFSet.{u}} (P : InternalForcing M)


variable {N X A B F D Y : ZFSet.{u}} (U : Space N)

def Reads (X F D Y : ZFSet.{u}) := ∀ x ∈ X, x ∈ Y ↔ ∃ p ∈ F, pair x p ∈ D

variable {W : Type (u+1)} {c : Env N W} {x f d y : W → ZFSet.{u}}
include U in
def Test.reads (hx : Slot c x) (hf : Slot c f) (hd : Slot c d) (hy : Slot c y) :
    Test c (fun w => Reads (x w) (f w) (d w) (y w)) :=
  Test.every U hx ((Test.mem Slot.new hy.up).iff
    (Test.someIn U hf.up (Test.edge U Slot.new.up Slot.new hd.up.up)))

include U in
theorem reader_exists (hx : X ∈ N) (hf : F ∈ N) (hd : D ∈ N) :
    ∃ Y ∈ N, Y ⊆ X ∧ Reads X F D Y := by
  have pars := two hf hd
  obtain ⟨Y,hy,e⟩ := select U hx pars (Test.someIn U (parameter pars 0)
    (Test.edge U input.up Slot.new (parameter pars 1).up))
  exact ⟨Y,hy,fun z hz => ((e _).mp hz).1,
    fun z hz => (e z).trans (and_iff_right hz)⟩

theorem Reads.unique {Y' : ZFSet.{u}} (hy : Y ⊆ X) (hy' : Y' ⊆ X)
    (h : Reads X F D Y) (h' : Reads X F D Y') : Y = Y' := by
  apply ZFSet.ext
  intro z
  exact ⟨fun hz => (h' z (hy hz)).mpr ((h z (hy hz)).mp hz),
    fun hz => (h z (hy' hz)).mpr ((h' z (hy' hz)).mp hz)⟩

include U in
theorem reader_graph (hx : X ∈ N) (hf : F ∈ N) (ha : A ∈ N) (hb : Pow N X B) :
    ∃ R ∈ N, IsFunc A B R ∧
      ∀ D ∈ A, ∀ Y ∈ B, pair D Y ∈ R ↔ Reads X F D Y := by
  have pars := ((two hx hf).cons ha).cons hb.1
  have test := Test.someIn U (parameter pars 1) (Test.someIn U (parameter pars 0).up
    ((Test.pairIs U Slot.new.up Slot.new input.up.up).and
    (Test.reads U (parameter pars 2).up.up (parameter pars 3).up.up Slot.new.up Slot.new)))
  obtain ⟨R,hr,h⟩ := select U (U.prod ha hb.1) pars test
  have iffR (D : ZFSet.{u}) (hd : D ∈ A) (Y : ZFSet.{u}) (hy : Y ∈ B) :
      pair D Y ∈ R ↔ Reads X F D Y := by
    rw [h]
    change _ ∧ (∃ a ∈ A, ∃ b ∈ B, pair D Y = pair a b ∧ Reads X F a b) ↔ _
    constructor
    · rintro ⟨_,a,_,b,_,eq,e⟩
      obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
      exact e
    · exact fun e => ⟨pair_mem_prod.mpr ⟨hd,hy⟩,D,hd,Y,hy,rfl,e⟩
  refine ⟨R,hr,⟨fun z hz => ((h z).mp hz).1,?_⟩,iffR⟩
  intro D hd
  obtain ⟨Y,hy,sub,e⟩ := reader_exists U hx hf (U.down ha hd)
  refine ⟨Y,(iffR _ hd _ ((hb.2 _).mpr ⟨hy,sub⟩)).mpr e,?_⟩
  intro Y' he
  have hY' := (pair_mem_prod.mp ((h _).mp he).1).2
  exact Reads.unique ((hb.2 _).mp hY').2 sub ((iffR _ hd _ hY').mp he) e

variable (Zf : GroundZF M) {G : Set P.Conditions} (hG : Generic P G)
include Zf hG in
theorem power_count (hx : X ∈ M) (ha : Pow M (prod X P.carrier) A)
    (hb : Pow (extension P G) X B) : ∃ R ∈ extension P G, Onto A B R := by
  have down := ground_subset_extension P (Zf.basic.checkFragment P) hG
  have f := filterSet_mem_extension P (Zf.basic.checkFragment P) hG
  obtain ⟨R,hr,funR,e⟩ := reader_graph (generic_space Zf hG) (down hx) f (down ha.1) hb
  refine ⟨R,hr,funR,?_⟩
  intro Y hy
  obtain ⟨hY,sub⟩ := (hb.2 Y).mp hy
  obtain ⟨D,hd,ds,k⟩ := reading P Zf hG hx hY
  have da := (ha.2 D).mpr ⟨hd,ds⟩
  refine ⟨D,da,(e D da Y hy).mpr ?_⟩
  intro x h
  rw [k x h]
  constructor
  · rintro ⟨p,hp,z⟩
    exact ⟨_,(mem_filterSet P G p).mpr hp,z⟩
  · rintro ⟨p,hp,z⟩
    have pc := (pair_mem_prod.mp (ds z)).2
    exact ⟨⟨p,pc⟩,(mem_filterSet P G ⟨p,pc⟩).mp hp,z⟩

include Zf in
theorem power_names (hx : X ∈ M) :
    ∃ A, Pow M (prod X P.carrier) A ∧ ∃ C : Code P, ∀ {G : Set P.Conditions}, Generic P G →
      Pow (extension P G) X (C.get G) ∧ ∃ R ∈ extension P G, Onto A (C.get G) R := by
  have W := ground_space P Zf
  obtain ⟨A,ha⟩ := W.power (W.prod hx P.carrier_mem)
  let C := Code.power Zf (Code.old Zf P hx)
  refine ⟨A,ha,C,fun {G} g => ?_⟩
  have hc := Code.power_get Zf (Code.old Zf P hx) g
  rw [Code.old_get Zf hx g] at hc
  exact ⟨hc,power_count P Zf g hx ha hc⟩

end MixedBV.Ground.Relative
end
