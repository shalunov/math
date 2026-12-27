import CrossLimit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P L T D Q R a p q x y b t u : M.obj} {G : Set M.obj}

variable {S : IU11121.Forcing.Order M.toSets} (B : Presentation S)

def DigitTable (B : Presentation S) (I τ U : M.obj) :=
  M.Rel I B.carrier U (fun i p =>
    ∃ v, Checked M B.carrier i v ∧ Belongs M B.edges p v τ)

theorem digits (I τ : M.obj) : ∃ U, DigitTable B I τ U := by
  obtain ⟨U,h⟩ := M.relate I B.carrier (push B.carrier (push B.edges (M.env τ)))
    (fun s => ∃ v, Checked M (s 2) (s 0) v ∧ Belongs M (s 3) (s 1) v (s 4))
    (by apply D.some; apply D.both; apply dChecked; apply dBelongs)
  exact ⟨U,h⟩

theorem digit_mem {I τ U i : M.obj} (d : DigitTable B I τ U)
    (g : Generic S G) (hi : M.mem i I) :
    (extension B g).mem (check B g i) (g.name τ) ↔ Bank13B2.read M G U i := by
  constructor
  · intro h
    obtain ⟨v,c⟩ := labels_total M B.carrier i
    rw [check_eq B g c] at h
    obtain ⟨p,hp,f⟩ := (satisfaction B g (.mem 0 1) (push v (M.env τ))).mp h
    exact ⟨p,hp,(d.2 _ _ hi ((B.valid _).mpr (g.valid _ hp))).mpr ⟨v,c,f⟩⟩
  · rintro ⟨p,hp,t⟩
    obtain ⟨v,c,f⟩ := (d.2 _ _ hi ((B.valid _).mpr (g.valid _ hp))).mp t
    rw [check_eq B g c]
    exact (satisfaction B g (.mem 0 1) (push v (M.env τ))).mpr ⟨p,hp,f⟩

theorem antichain_digits (I τ : M.obj) :
    ∃ U f, DigitTable B I τ U ∧ M.Map f I (M.power B.carrier) ∧
      ∀ i, M.mem i I → thin M B.carrier B.edges U i (M.app f i) ∧
        ∀ {G : Set M.obj} (g : Generic S G),
          ((extension B g).mem (check B g i) (g.name τ) ↔
            ∃ p ∈ G, M.mem p (M.app f i)) := by
  obtain ⟨U,h⟩ := digits B I τ
  obtain ⟨f,m,l⟩ := thin_family (graph_order B) I U
  exact ⟨U,f,h,m,fun i hi => ⟨l i hi,fun g =>
    (digit_mem B h g hi).trans (agrees (graph_order B) (to_meets B g) (l i hi))⟩⟩

end IU13B2.Dyadic.Cross
