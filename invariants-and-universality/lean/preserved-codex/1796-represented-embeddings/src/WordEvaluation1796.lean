import FreeLabels1796

/-! An output label is chosen by the actual Boolean addition and scaling
tables for each formal sum. Distinct labels may denote equal vectors. -/
noncomputable section
namespace IU1796.Selector
open Filter IU1794.Extension FixedCardinal.SectionHost
universe u v
variable {M : Hull.{u}} {G : Generic M C.{u}} {D : Type v}
  [NormedAddCommGroup D] [NormedSpace ℚ D]
abbrev AddTab := Label.{u} → Label.{u} → Label.{u} → C.{u}
abbrev SmulTab := ℚ → Label.{u} → Label.{u} → C.{u}

def Correct (P : IU1796.Presentation G Label.{u} D) (a : AddTab.{u}) (s : SmulTab.{u}) :=
  (∀ i j k : Trace M Label.{u}, G.holds (a i.val j.val k.val) ↔ P.plus i j = k) ∧
  ∀ (r : ℚ) (i j : Trace M Label.{u}), G.holds (s r i.val j.val) ↔ P.scale r i = j

def fill (P : IU1796.Presentation G Label.{u} D) (i : Label.{u}) : D := by
  classical
  exact if h : Has M i then P.d ⟨i,h⟩ else 0

def lin (P : IU1796.Presentation G Label.{u} D) := Finsupp.linearCombination ℚ (fill P)

theorem single (P : IU1796.Presentation G Label.{u} D) (i : Trace M Label.{u}) (q : ℚ) :
    lin P (Finsupp.single i.val q) = q • P.d i := by
  rw [lin,Finsupp.linearCombination_single,fill,dite_eq_left i.property]

theorem row_label (a : AddTab.{u}) (s : SmulTab.{u}) (x : Vec.{u}) :
    ∃ r : Label.{u} → C.{u}, ∀ᶠ M in club, ∀ G : Generic M C.{u},
      ∀ (D : Type v) [NormedAddCommGroup D] [NormedSpace ℚ D]
        (P : IU1796.Presentation G Label.{u} D), Correct P a s →
        ∃ i : Trace M Label.{u}, P.d i = lin P x ∧
          ∀ k : Trace M Label.{u}, G.holds (r k.val) ↔ i = k := by
  induction x using Finsupp.induction with
  | zero =>
    let l := addr.{u}.symm 0
    refine ⟨s 0 l,?_⟩
    filter_upwards [has l] with M hl G D _ _ P p
    exact ⟨P.scale 0 ⟨l,hl⟩,by rw [P.smul_eq,zero_smul,map_zero],p.2 0 ⟨l,hl⟩⟩
  | single_add i q x _ _ ih =>
    obtain ⟨r,hr⟩ := ih
    let z (k : Label.{u}) := ⨆ m : Label.{u}, ⨆ n : Label.{u}, s q i m ⊓ r n ⊓ a m n k
    have t (k : Label.{u}) := Truth.someS fun m => Truth.someS fun n =>
      ((Truth.atom (s q i m)).and (Truth.atom (r n))).and (Truth.atom (a m n k))
    unfold Truth at t
    refine ⟨z,?_⟩
    filter_upwards [has i,hr,diagonalS t] with M hi b e G D _ _ P p
    obtain ⟨j,hj,f⟩ := b G D P p
    let w : Trace M Label.{u} := ⟨i,hi⟩
    refine ⟨P.plus (P.scale q w) j,?_,fun k => (e _ k.property G).trans ?_⟩
    · rw [P.add_eq,P.smul_eq,hj,map_add,single P w]
    constructor
    · rintro ⟨m,hm,n,hn,⟨hs,rn⟩,add⟩
      rw [(p.2 q w ⟨m,hm⟩).mp hs,(f ⟨n,hn⟩).mp rn]
      exact (p.1 _ _ _).mp add
    · intro he
      exact ⟨_,(P.scale q w).property,_,j.property,
        ⟨(p.2 q w _).mpr rfl,(f _).mpr rfl⟩,(p.1 _ _ _).mpr he⟩

def Encodes (G : Generic M C.{u}) (b : Trace M Label.{u} → Trace M Label.{u}) : Prop :=
  ∃ f : Label.{u} → Label.{u} → C.{u}, Has M f ∧
    ∀ i j : Trace M Label.{u}, G.holds (f i.val j.val) ↔ b i = j

theorem evaluator :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ (D : Type v) [NormedAddCommGroup D]
      [NormedSpace ℚ D] (P : IU1796.Presentation G Label.{u} D),
      ∃ b, Encodes G b ∧ ∀ i, P.d (b i) = lin P (addr i.val) := by
  choose r hr using row_label.{u,v}
  filter_upwards [diagonalS fun a => diagonalS fun s =>
    (has (fun i : Label.{u} => r a s (addr i))).and
      (diagonalS fun i : Label.{u} => hr a s (addr i))]
    with M h G D _ _ P
  obtain ⟨a,ha,add⟩ := P.add_code
  obtain ⟨s,hs,smul⟩ := P.smul_code
  obtain ⟨f,g⟩ := h a ha s hs
  choose b k e using fun i : Trace M Label.{u} => g i.val i.property G D P ⟨add,smul⟩
  exact ⟨b,⟨_,f,e⟩,k⟩

end IU1796.Selector
