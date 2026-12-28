import IU11121RowsPanel
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def Compare (V : ZFCModel.{0}) (rev : Bool) (i b μ ρ a : V.obj) :=
  ∀ u v e t, V.mem u b → V.mem v b → Panel V a u e → ProdSet V.toSets u v t →
    (∀ x s, V.mem x u → SectionAt V.toSets i a x s → DirectedLe V rev (V.app μ s) (V.app μ v)) →
    DirectedLe V rev (V.app ρ e) (V.app ρ t)

def Balance (V : ZFCModel.{0}) (i b μ ρ a : V.obj) :=
  ∀ rev, Compare V rev i b μ ρ a

def Price (V : ZFCModel.{0}) (rev : Bool) (μ a e : V.obj) :=
  ∀ x y, V.atPair μ a x → V.atPair μ e y → DirectedLe V rev x y

def RawCompare (V : ZFCModel.{0}) (rev : Bool) (i b μ ρ a : V.obj) :=
  ∀ u v e t, V.mem u b → V.mem v b → Panel V a u e → ProdSet V.toSets u v t →
    (∀ x s, V.mem x u → SectionAt V.toSets i a x s → Price V rev μ s v) → Price V rev ρ e t

theorem dCompare (V : ZFCModel.{0}) (rev : Bool) (i b μ ρ a : Nat) :
    V.D (fun z => RawCompare V rev (z i) (z b) (z μ) (z ρ) (z a)) := by
  cases rev <;> unfold RawCompare Price Panel ProdSet SectionAt DirectedLe <;> simp only [Bool.false_eq_true,
    ite_false,ite_true] <;> sets16410

theorem price_iff {rev : Bool} (pr : Probability V.toSets i b μ) (ma : V.mem a b) (me : V.mem e b) :
    Price V rev μ a e ↔ DirectedLe V rev (V.app μ a) (V.app μ e) := by
  obtain ⟨_,m⟩ := pr.2.1
  exact ⟨fun h => h _ _ (m.2 _ ma).2 (m.2 _ me).2,
    fun h _ _ l r => map_at m l ▸ map_at m r ▸ h⟩

theorem section_measured (law : Law V i b μ p d ρ) (ma : V.mem a d) (mx : V.mem x i)
    (sec : SectionAt V.toSets i a x s) : V.mem s b := by
  obtain ⟨_,mf,ev⟩ := sections law.1.2.1.1 law.2.1 ma
  exact section_eq (ev _ mx) sec ▸ (mf.2 _ mx).1

theorem compare_iff {rev : Bool} (law : Law V i b μ p d ρ) (ma : V.mem a d) :
    RawCompare V rev i b μ ρ a ↔ Compare V rev i b μ ρ a := by
  refine forall_congr' fun u => forall_congr' fun v => forall_congr' fun e =>
    forall_congr' fun t => imp_congr_right fun mu => imp_congr_right fun mv =>
      imp_congr_right fun h => imp_congr_right fun k => imp_congr ?_ (price_iff law.2.2.1
        (panel_measured law ma mu h) (law.2.1.2.2.1 _ ⟨_,_,mu,mv,k⟩))
  exact forall_congr' fun x => forall_congr' fun s => imp_congr_right fun mx =>
    imp_congr_right fun sec => price_iff law.1.2.1
      (section_measured law ma (event_subset law.1.2.1.1 mu _ mx) sec) mv

theorem balance_set (law : Law V i b μ p d ρ) :
    ∃ T, ∀ a, V.mem a T ↔ V.mem a d ∧ Balance V i b μ ρ a := by
  obtain ⟨T,hT⟩ := V.cut d (push i (push b (push μ (V.env ρ))))
    (fun z => RawCompare V false (z 1) (z 2) (z 3) (z 4) (z 0) ∧
      RawCompare V true (z 1) (z 2) (z 3) (z 4) (z 0))
    ((dCompare V false 1 2 3 4 0).both (dCompare V true 1 2 3 4 0))
  refine ⟨T,fun a => (hT _).trans (and_congr_right fun ma => ?_)⟩
  exact ⟨fun h rev => by cases rev; exact (compare_iff law ma).mp h.1; exact (compare_iff law ma).mp h.2,
    fun h => ⟨(compare_iff law ma).mpr (h false),(compare_iff law ma).mpr (h true)⟩⟩

theorem cylinder_balance (law : Law V i b μ p d ρ) (ms : V.mem s b)
    (box : ProdSet V.toSets i s a) : Balance V i b μ ρ a := by
  intro rev u v e t mu mv panel prod cmp
  have sig := law.1.2.1.1
  have ui := event_subset sig mu
  have ea := panel_cylinder box ui panel
  have m := law.2.2.2.1 _ _ _ mu ms ea
  have n := law.2.2.2.1 _ _ _ mu mv prod
  by_cases some : ∃ x, V.mem x u
  · obtain ⟨x,mx⟩ := some
    have le := cmp x s mx (fun z => by
      rw [prod_mem box,and_iff_right (ui _ mx)]
      exact ⟨fun h => ⟨event_subset sig ms _ h,h⟩,And.right⟩)
    cases rev
    · exact product_le m n le
    exact product_le n m le
  have emp {w} (z) (h : ProdSet V.toSets u z w) : w = V.empty := by
    apply V.laws.ext
    intro y
    rw [h]
    exact iff_of_false (fun ⟨x,_,m,_⟩ => some ⟨x,m⟩) (V.laws.empty_spec _)
  have eq : e = t := (emp _ ea).trans (emp _ prod).symm
  rw [eq]
  cases rev <;> exact fun _ h => h

end
end IU11121.Spectra.FreshRows
