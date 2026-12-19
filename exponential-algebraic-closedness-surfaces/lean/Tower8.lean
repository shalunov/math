module
public import Strips8
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Local

variable {n m k : ℕ} {α : Type} {U : Set (α → ℂ)}

def back (n : ℕ) : (k : ℕ) → Space (n+k) → Space n
  | 0,x => x
  | k+1,x => back n k (tail x)

def front (n : ℕ) : (k : ℕ) → Space (n+k) → Space k
  | 0,_ => 0
  | k+1,x => put (x 0) (front n k (tail x))

theorem back_tuple {x : α → Space (n+k)} (hx : Tuple U x) :
    Tuple U (fun a => back n k (x a)) := by
  induction k with
  | zero => exact hx
  | succ k ih => exact ih (tail_tuple hx)

theorem front_tuple {x : α → Space (n+k)} (hx : Tuple U x) :
    Tuple U (fun a => front n k (x a)) := by
  induction k with
  | zero => exact fixed
  | succ k ih => exact tup_put (hx 0) (ih (tail_tuple hx))

theorem front_cont (n k : ℕ) : Continuous (front n k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact Continuous.finCons (A := fun _ : Fin (k+1) => ℝ) (continuous_apply 0)
      (ih.comp (show Continuous (tail (n := n+k)) from continuous_pi fun i => continuous_apply i.succ))

theorem assemble (r : Space n) (v : Space k) :
    ∃ x : Space (n+k), back n k x = r ∧ front n k x = v := by
  induction k with
  | zero => exact ⟨r,rfl,Subsingleton.elim ..⟩
  | succ k ih =>
    obtain ⟨x,hx,he⟩ := ih (tail v)
    refine ⟨put (v 0) x,?_,?_⟩
    · rw [back,unput,hx]
    rw [front,unput,first_put,he]
    exact Fin.cons_self_tail _

def SheetCover (n k : ℕ) (S : Set (Space (n+k))) :=
  ∃ (ι : Type) (_ : Fintype ι) (F : ι → Chart n (n+k)), ∀ r y,
    y ∈ S ∧ back n k y = r ↔ ∃ i, (F i).Hits r y

def first (S : Set (Space n)) (hs : Def S) : Chart n n where
  S := S
  base := hs
  q := 0
  f x _ := x
  graph := fun hr hv hy => ((cube_term hv).conj (at_tuple hs hr)).conj (same hr hy)
  vertical _ _ := continuousOn_const
  horizontal _ _ := continuousOn_id

theorem base_cover {S : Set (Space n)} (hs : Def S) : SheetCover n 0 S := by
  refine ⟨Unit,inferInstance,fun _ => first S hs,fun r y => ?_⟩
  change y ∈ S ∧ y = r ↔ _
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨(),h,0,fun i => Fin.elim0 (show Fin 0 from i),rfl⟩
  rintro ⟨_,h,_,_,e⟩
  change r = y at e
  subst y
  exact ⟨h,rfl⟩

theorem combine_cover {S T : Set (Space (n+k))} (hs : SheetCover n k S)
    (ht : SheetCover n k T) : SheetCover n k (S ∪ T) := by
  obtain ⟨ι,I,A,ha⟩ := hs
  obtain ⟨κ,J,B,hb⟩ := ht
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim A B,fun r y => ?_⟩
  rw [mem_union,or_and_right,ha,hb]
  exact ⟨by rintro (⟨i,h⟩|⟨j,h⟩); exact ⟨.inl i,h⟩; exact ⟨.inr j,h⟩,
    by rintro ⟨i|j,h⟩; exact Or.inl ⟨i,h⟩; exact Or.inr ⟨j,h⟩⟩

theorem cover_band {S : Set (Space (n+k))} {f g : Space (n+k) → ℝ}
    (hs : SheetCover n k S) (hf : Graph S f) (hg : Graph S g)
    (hF : ContinuousOn f S) (hG : ContinuousOn g S) :
    SheetCover n (k+1) (band f g S) := by
  obtain ⟨ι,I,A,ha⟩ := hs
  have hm (i) : (A i).Into S :=
    fun r hr v hv => ((ha _ _).mpr ⟨i,hr,v,hv,rfl⟩).1
  refine ⟨ι,I,fun i => (A i).extend (hm i) hf hg hF hG,fun r y => ?_⟩
  simp only [Chart.extend_hits,exists_and_right,← ha,back]
  exact and_right_comm

/-- Peeling one real coordinate at a time. Only the peeled coordinates
must be bounded. The period base is allowed to be unbounded. -/
theorem tower (u : Unary) {S : Set (Space (n+k))} (hs : Def S)
    (hb : ∀ x ∈ S, cube (front n k x)) : SheetCover n k S := by
  induction k with
  | zero => exact base_cover hs
  | succ k ih =>
    have he (x) (hx : x ∈ S) : x 0 ∈ Ioo (0:ℝ) 1 := by
      have h := hb x hx 0
      simpa only [front,first_put,mem_Ioo] using h
    have hd := split_last u hs he
    clear hs he
    induction hd with
    | nil =>
      exact ⟨Empty,inferInstance,Empty.elim,fun _ _ => by simp⟩
    | join _ _ ha hb' =>
      exact combine_cover (ha fun x h => hb x (.inl h)) (hb' fun x h => hb x (.inr h))
    | one hl =>
      obtain ⟨T,g,h,ht,hg,hh,hg',hh',rfl⟩ := hl
      refine cover_band (ih ht ?_) hg hh hg' hh'
      intro x hx
      have hy : put (blend (g x) (h x) (1/2)) x ∈ band g h T :=
        band_at.mpr ⟨hx,1/2,by norm_num,rfl⟩
      have h' := tail_cube (hb _ hy)
      simpa only [front,unput] using h'

end EAC.ResultI.Count.HP.Local
end
