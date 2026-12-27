import IU222ObservationLaw
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {Q : Real M → Prop} {X Y Z : Real M → Real M} {r s : Real M}

def readIndex (Y Z : Real M → Real M) (r : Real M) := leastRead (Y r) (Z r)

theorem ChangeData.swap (h : ChangeData Q X Y Z) : ChangeData Q X Z Y :=
  ⟨h.domain,h.input,h.right,h.left,h.reverse,h.recover,fun _ t => (h.link _ t).symm⟩

theorem ChangeData.indexD (h : ChangeData Q X Y Z) : IndexD M (readIndex Y Z) :=
  fun a => leastReadD (h.left a) (h.right a)

theorem ChangeData.same (h : ChangeData Q X Y Z) (a : Q r) (b : Q s) (e : Y r = Y s) :
    readIndex Y Z r = readIndex Y Z s ↔ Z r = Z s := by
  have u := ((degree_eq _ _).mp (h.link _ a)).2
  rw [e] at u
  rw [readIndex,readIndex,e]
  exact same_cell u ((degree_eq _ _).mp (h.link _ b)).2

theorem ChangeData.code (h : ChangeData Q X Y Z) :
    ∃ B D : Real M, ∃ H L : M.obj, Borel H B ∧ Borel L D ∧
      ∀ r, Q r → Recode H L (Y r) (Z r) ∧ Recode H L (Z r) (Y r) := by
  obtain ⟨B,D,H,L,u,v,g⟩ := recoders M
  refine ⟨B,D,H,L,u,v,fun r a => ?_⟩
  obtain ⟨l,t⟩ := (degree_eq _ _).mp (h.link _ a)
  exact ⟨g _ _ t,g _ _ l⟩

def past (X Y : Real M → Real M) (b d j : N M) (r s : Real M) :=
  Y r = Y s ∧ Agree (X r) (X s) (baseAt b d j)

theorem change_cells (h : ChangeData Q X Y Z) (a : Q r) (t : Q s) (b d j : N M) :
    (past X Y b d j r s ∧ readIndex Y Z r = readIndex Y Z s) ↔
    (past X Z b d j r s ∧ readIndex Z Y r = readIndex Z Y s) := by
  constructor
  · rintro ⟨⟨e,v⟩,u⟩
    have g := (h.same a t e).mp u
    exact ⟨⟨g,v⟩,(h.swap.same a t g).mpr e⟩
  rintro ⟨⟨e,v⟩,u⟩
  have g := (h.swap.same a t e).mp u
  exact ⟨⟨g,v⟩,(h.same a t g).mpr e⟩

theorem past_digit (X Y : Real M → Real M) (b d j : N M) (r s : Real M) :
    past X Y b d (S j) r s ↔
      past X Y b d j r s ∧ digitWord b d j (X r) = digitWord b d j (X s) := by
  constructor
  · rintro ⟨e,h⟩
    have a := h.mono (base_mono b d (.inr (next j)))
    exact ⟨⟨e,a⟩,(digit_eq a).mpr h⟩
  exact fun ⟨⟨e,h⟩,v⟩ => ⟨e,(digit_eq h).mp v⟩

theorem join_inj {a b c d : Real M} (e : join a b = join c d) : a = c ∧ b = d := by
  constructor
  · apply Real.by_bit
    intro i
    rw [← (join_spec a b i).1,e,(join_spec _ _ i).1]
  apply Real.by_bit
  intro i
  rw [← (join_spec a b i).2,e,(join_spec _ _ i).2]

theorem join_agree {a b c d : Real M} {m : N M} (h : Agree a c m) (v : Agree b d m) :
    Agree (join a b) (join c d) m := by
  intro k l
  obtain ⟨i,e|e⟩ := parity k
  · subst k
    rw [ev,(join_spec _ _ _).1,(join_spec _ _ _).1]
    exact h _ (llt (leP _ _) l)
  subst k
  rw [ev,(join_spec _ _ _).2,(join_spec _ _ _).2]
  exact v _ (llt (leP _ _) (trans (next _) l))

/-- The actual J event can be recovered to arbitrary precision from a
single finite observation prefix and the preceding complete input blocks.
This is an approximation in the original dyadic budget. -/
theorem index_approx (ad : AD M) (h : ChangeData Q X Y Z) (b d : N M)
    (l : 0 < d) (k : N M) :
    ∃ t, Thin (fun r => Q r ∧ ¬Lookup t (join (Y r) (X r)) = readIndex Y Z r) k ∧
      ∀ j, lo t ≤ j → ∀ r s,
        Agree (Y r) (Y s) j → Agree (X r) (X s) (baseAt b d j) →
        Lookup t (join (Y r) (X r)) = Lookup t (join (Y s) (X s)) := by
  obtain ⟨t,w⟩ := prefix_table (Y:=fun r => join (Y r) (X r)) ad h.domain
    (fun a => (h.left a).join (h.input a)) h.indexD (fun r s u v e =>
      congrArg _ (h.recover r s u v (join_inj e).2 (join_inj e).1)) k
  refine ⟨t,w,fun j m r s y x => ?_⟩
  exact congrArg (look (hi t)) (cyl_eq (join_agree (y.mono m)
    (x.mono (ll m (base_cover l b j)))))

def comparisonTape (Y Z : Real M → Real M) (s : Real M) :=
  join (Y s) (join (Z s) (join (tag (readIndex Y Z s)) (tag (readIndex Z Y s))))

theorem comparison_borel (ad : AD M) {G : M.obj} {n k : N M}
    {f : Fn M} {T : N M → Real M → N M}
    (h : Chart k f) (t : Indices M T) :
    ∃ H, ∃ B U : Real M, Borel H B ∧ Small U ∧ ∀ s, ¬AllOpen U s →
      ∀ a, stripe (value H s) a =
        comparisonTape (observe k f (received G T)) (observe k f (shifted G n a T)) s := by
  apply borel_bank ad
  intro Γ A a r u v
  let i := labelD h v
  let y := residualD k v
  let Y := receivedD G t i y
  let Z := receivedD G t (liftD G n u i y) (acts u y)
  exact Y.join (Z.join ((tagD (leastReadD Y Z)).join (tagD (leastReadD Z Y))))

end IU222FO.Decode
