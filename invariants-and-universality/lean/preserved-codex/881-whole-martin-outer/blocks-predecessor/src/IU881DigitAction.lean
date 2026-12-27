import IU881DigitTags
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

variable {r s t u v : N M}

theorem child_prefix (x : Real M) (g : belowWord m (Cyl x (start l m k)) c) :
    ∃ y : Real M, c = Cyl y (start l m (S k)) ∧ TapePrefix M (start l m k) x y := by
  have h : Level (start l m k) (Cyl x (start l m k)) := ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := at_next h g
  have p := leaf_sub h g y.v ((inputCell_spec _ _).mpr ⟨(M.power_spec _ _).mpr y.sub,
    by rw [view_eq]; exact own _ _⟩)
  rw [inputCell_spec,view_eq] at p
  exact ⟨y,rfl,agreeCyl p.2⟩

theorem symbol_valid (x : Real M) (g : belowWord m (Cyl x (start l m k)) c)
    (h : r < width M m) : symbol l m k c r = 0 ∨ symbol l m k c r = 1 := by
  obtain ⟨y,rfl,_⟩ := child_prefix x g
  rw [symbol_bit y k h]
  exact two_bits _ _

def offsetSymbol (l : N M) (m : Nat) (r t k : N M) (x : Real M) (c i : N M) :=
  if i = r ∧ carries (plus l r) (width M m) t k x then toggleBit (symbol l m k c i)
  else symbol l m k c i

theorem translation_image (p : r < width M m) (e : 0 < width M m) (v : t = 0 ∨ t = 1)
    (x : Real M) (u : belowWord m (Cyl x (start l m k)) c) {i : N M} (z : i < width M m) :
    symbol l m k ((translation l (plus l r) e v).image c) i = offsetSymbol l m r t k x c i := by
  obtain ⟨y,rfl,g⟩ := child_prefix x u
  rw [Motion.image_cyl,symbol_bit _ _ z]
  change bit (lineTranslate _ _ _ y) _ = _
  rw [translate_bit,offsetSymbol,symbol_bit y k z]
  have h : carryAt (plus l r) (width M m) t (lineSlot (plus l i) (width M m) k) y ↔
      i = r ∧ carries (plus l r) (width M m) t k x := by
    by_cases a : i = r
    · subst i
      rw [carry_slot _ _ _ e,and_iff_right rfl]
      apply forall_congr'
      intro j
      apply forall_congr'
      intro b
      rw [g _ (slot_before (offset_slot l p) e b)]
    exact iff_of_false (fun ⟨j,w,_⟩ => slot_neq (offset_slot l z) (offset_slot l p) e
      (fun g => a (cancel g)) k j w) (fun g => a g.1)
  by_cases d : i = r ∧ carries (plus l r) (width M m) t k x
  · rw [ite_eq_left (h.mpr d),ite_eq_left d]
  rw [ite_eq_right (fun t => d (h.mp t)),ite_eq_right d]

theorem xor_four (a b c d : N M) :
    bx (bx a b) (bx c d) = bx (bx a c) (bx b d) := by
  rw [bx_swap,← bx_swap a b c,bxc b c,bx_swap,bx_swap]

theorem bx_bit (a b : N M) : bx a b = 0 ∨ bx a b = 1 := by
  rw [← bx_normal a b,IU823FO.bool]
  split <;> simp

/-- v codes the difference of the two next letters. -/
def difference (l : N M) (m : Nat) (k c u v : N M) :=
  ∀ i, i < width M m → bx (symbol l m k c i) (symbol l m k u i) = look v i

theorem shear_difference (p : r < width M m) (q : s < width M m) (e : r ≠ s)
    (h : t = 0 ∨ t = 1) (x : Real M) (g : belowWord m (Cyl x (start l m k)) c)
    (g' : belowWord m (Cyl x (start l m k)) u) (a : star (width M m) v)
    (o : difference l m k c u v) :
    let T := signedShear (offsets l p q e) h
    difference l m k (T.image c) (T.image u) (tagMap (width M m) r s v) := by
  intro T i z
  unfold T
  rw [shear_image p q e h x g z,shear_image p q e h x g' z,tag_read r s a.1 z]
  by_cases b : i = r
  · subst i
    simp only [affine,linear,ite_true]
    rw [bx_same (bx_bit _ _) (bx_bit _ _) (carry_bit _ _ _ _ _ _),xor_four,o _ p,o _ q]
  simp only [affine,linear,ite_eq_right b,o i z]

theorem translation_difference (p : r < width M m) (e : 0 < width M m)
    (h : t = 0 ∨ t = 1) (x : Real M) (g : belowWord m (Cyl x (start l m k)) c)
    (g' : belowWord m (Cyl x (start l m k)) u) (o : difference l m k c u v) :
    let T := translation l (plus l r) e h
    difference l m k (T.image c) (T.image u) v := by
  intro T i z
  unfold T
  rw [translation_image p e h x g z,translation_image p e h x g' z,← o i z,offsetSymbol,offsetSymbol]
  split
  · rcases symbol_valid x g z with f|f <;> rcases symbol_valid x g' z with y|y <;>
      simp [f,y,bx,toggleBit,nz]
  rfl

end IU881.Freeze.Block
