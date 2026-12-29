import RR.ModelCover
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

/-- Numerical lookup in one finite table, indexed by row and visible prefix. -/
def program (m T i : N M) (a : Real M) := look T (cp i (Cyl a m))

theorem make_table (m n : N M) (C : Real M) :
    ∃ T, ∀ i, i < n → ∀ a, (∃ e, stage C (cp i e) m a) →
      OpenAt C (cp i (program m T i a)) a := by
  let P := fun p e => stage C (cp (lo p) e) m (sample (hi p))
  let f := fun p => minim (P p)
  have d : SeqDef M P := fun i e => stageD (RV.const _) (i.lo.cp e)
    (Num.const _) (sampleD i.hi)
  have g : Inside f := graph_exists (minD (P:=fun x => P (asN M x))
    (d (Num.norm (V.root M)).up (Num.norm (V.last _))))
  let b := S (cp n (lastWord m))
  refine ⟨tab b f,fun i l a h => ?_⟩
  let w := Cyl a m
  let p := cp i w
  have r : p < b := ltS.mpr (cpMono (le_of_lt l) (level_le _ _ ⟨a,rfl⟩))
  have t : ∃ e, P p e := by
    obtain ⟨e,u⟩ := h
    refine ⟨e,?_⟩
    rw [show P p e = stage C (cp (lo p) e) m (sample (hi p)) from rfl,
      show p = cp i w from rfl,lo_cp,hi_cp]
    exact stageL _ _ _ _ _ (agreeCyl (sample_mem _)) u
  have v : P p (f p) := (min_spec (SeqDef.row d p) t).1
  have j : stage C (cp i (f p)) m (sample w) := by
    simpa only [P,p,lo_cp,hi_cp] using v
  change OpenAt C (cp i (look (tab b f) p)) a
  rw [look_tab g r]
  apply stage_open
  exact stageL _ _ m _ _ (fun q u => (agreeCyl (sample_mem w) q u).symm) j

def Requests (M : Model.{u}) (P : N M → N M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {a : Γ → Real M},
    Num A i → Num A j → RV A a → D A (fun z => P (i z) (j z) (a z))

/-- A finite table of witnesses on a single large closed domain. Both
the number of requests and the precision may be nonstandard. -/
theorem finite_table (ad : AD M) {P : N M → N M → Real M → Prop}
    (d : Requests M P) (k n : N M) (h : ∀ i, i < n → ∀ a, ∃ e, P i e a) :
    ∃ (U : Real M) (m T : N M), Thin (OpenAt U 0) k ∧
      ∀ a, ¬OpenAt U 0 a → ∀ i, i < n → P i (program m T i a) a := by
  let F := fun p => P (lo p) (hi p)
  have v : ChoiceDef M F := fun p a => d p.lo p.hi a
  obtain ⟨U,C,l,q⟩ := open_rows ad v k
  have r (a) (s : ¬OpenAt U 0 a) (i e : N M) :
      P i e a ↔ OpenAt C (cp i e) a := by
    simpa only [F,lo_cp,hi_cp] using q a s (cp i e)
  obtain ⟨m,w⟩ := locate_all (U:=U) (C:=C) n (by
    intro i b a s
    obtain ⟨e,t⟩ := h i b a
    exact ⟨e,(r a s i e).mp t⟩)
  obtain ⟨T,g⟩ := make_table m n C
  exact ⟨U,m,T,l,fun a s i b => (r a s _ _).mpr (g i b a (w i b a s))⟩

end RR.Internal
