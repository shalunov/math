import RR.ModelCorrelation
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Joint Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {Q F C : N M → N M → Prop} {d n r : N M} {x y : Fn M}

def rowCount (P : N M → N M → Prop) (i : N M) := count (P i)
def gridSize (P : N M → N M → Prop) (n : N M) := count (Pairs P n)

theorem count_in (g : SeqDef M Q) : Inside (rowCount Q) :=
  graph_exists (g.size (Num.norm (V.root M)))

theorem rows_total (g : SeqDef M Q) (l : ∀ i w, Q i w → Level d w) (n : N M) :
    gridSize Q n = accum (rowCount Q) n := by
  have y := count_in g
  have a : SeqDef M (Pairs Q) := pairsD g
  have b (i) := counted (a.row i) (pairs_bound l i)
  apply D.ind (r:=fun i => gridSize Q i = accum (rowCount Q) i) _ _ _ n
  · let t := Num.norm (V.root M)
    exact (a.size t).eq (accumD y t)
  · rw [accum_zero y]
    exact (Card.zero (P:=Pairs Q 0) (fun _ ⟨_,_,_,e,_⟩ => lt0 _ e)).value
  intro i ih
  rw [accum_s y,← ih]
  let P := fun z => ∃ w, Q i w ∧ cp i w = z
  have c : Card P (count (Q i)) :=
    (finite_level (g.row i) (l i)).map (f:=cp i) (graph_exists (by fd))
      (fun _ _ _ _ h => (cp_inj h).2) (fun _ => Iff.rfl)
  apply Card.value
  apply (b i).add c
  · rintro _ ⟨j,w,rfl,e,_⟩ ⟨_,_,h⟩
    exact ne_of_lt e (cp_inj h).1.symm
  intro z
  constructor
  · rintro ⟨j,w,rfl,e,t⟩
    rcases ltS.mp e with rfl|q
    · exact .inr ⟨_,t,rfl⟩
    exact .inl ⟨_,_,rfl,q,t⟩
  rintro (⟨j,w,rfl,e,t⟩|⟨w,t,rfl⟩)
  · exact ⟨_,_,rfl,trans e (next _),t⟩
  exact ⟨_,_,rfl,next _,t⟩

def yes (F Q : N M → N M → Prop) (i w : N M) := F i w ∧ Q i w
def no (F Q : N M → N M → Prop) (i w : N M) := F i w ∧ ¬Q i w
def amplitude (C Q : N M → N M → Prop) (i : N M) :=
  distance (rowCount (yes C Q) i) (rowCount (no C Q) i)

theorem yesD (f : SeqDef M F) (q : SeqDef M Q) : SeqDef M (yes F Q) :=
  fun a b => (f a b).and (q a b)
theorem noD (f : SeqDef M F) (q : SeqDef M Q) : SeqDef M (no F Q) :=
  fun a b => (f a b).and (q a b).neg

theorem clopen_error (f : SeqDef M F) (c : SeqDef M C) (q : SeqDef M Q)
    (l : ∀ i w, F i w → Level d w) (s : ∀ i w, C i w → F i w) (i : N M) :
    rowCount (yes F Q) i ≤ plus (rowCount (no F Q) i)
      (plus (rowCount (no F C) i) (amplitude C Q i)) := by
  have u := finite_level (SeqDef.row (yesD f q) i) (n:=d) (fun w h => l i w h.1)
  have v := finite_level (SeqDef.row (yesD c q) i) (n:=d) (fun w h => l i w (s i w h.1))
  have z := finite_level (SeqDef.row (noD f c) i) (n:=d) (fun w h => l i w h.1)
  have a := finite_level (SeqDef.row (noD c q) i) (n:=d) (fun w h => l i w (s i w h.1))
  have b := finite_level (SeqDef.row (noD f q) i) (n:=d) (fun w h => l i w h.1)
  have t := a.subset b (fun w h => ⟨s _ _ h.1,h.2⟩)
  apply ll (union_count u v z (SeqDef.row (yesD c q) i) (SeqDef.row (noD f c) i)
    (fun w h => if e : C i w then .inl ⟨e,h.2⟩ else .inr ⟨h.1,e⟩))
  rw [comm (rowCount (no F C) i),← add_assoc]
  exact monoL _ (ll (to_distance _ _) (monoL _ t))

theorem signed_bound (f : SeqDef M F) (c : SeqDef M C) (q : SeqDef M Q)
    (l : ∀ i w, F i w → Level d w) (s : ∀ i w, C i w → F i w)
    (err : stretch (gridSize (no F C) n) (S r) ≤ stretch n d)
    (mass : stretch (accum (fun i => square (amplitude C Q i)) n)
      (ev (S r)) ≤ stretch (stretch n d) d) :
    stretch (gridSize (yes F Q) n) r ≤ plus (stretch (gridSize (no F Q) n) r) (stretch n d) := by
  rw [rows_total (noD f c) (d:=d) (fun i w a => l i w a.1)] at err
  rw [rows_total (yesD f q) (d:=d) (fun i w a => l i w a.1),
    rows_total (noD f q) (d:=d) (fun i w a => l i w a.1)]
  exact decorrelate (count_in (yesD f q)) (count_in (noD f q)) (count_in (noD f c))
    (dist_in (count_in (yesD c q)) (count_in (noD c q)))
    (fun i _ => clopen_error f c q l s i) err mass

/-- In a column w the selected bit is compared with an arbitrary
outside bit. Its sign can depend on the entire outside row. -/
def signAt (x y : Fn M) (i w : N M) := bit (sample w) (x i) = y i
def coefficient (C : N M → N M → Prop) (i k : N M) :=
  distance (count (fun w => C i w ∧ bit (sample w) k = 1))
    (count (fun w => C i w ∧ bit (sample w) k = 0))

theorem signD (a : Inside x) (b : Inside y) : SeqDef M (signAt x y) :=
  fun u v => (bitD (sampleD v) ((FnV.fixed a).call u)).eq ((FnV.fixed b).call u)

theorem signed_coefficient (C : N M → N M → Prop) (x y : Fn M) (i : N M)
    (t : y i = 0 ∨ y i = 1) :
    amplitude C (signAt x y) i = coefficient C i (x i) := by
  have z (w : N M) : bit (sample w) (x i) = 0 ∨ bit (sample w) (x i) = 1 := by
    unfold bit; split <;> simp
  unfold amplitude rowCount yes no signAt coefficient
  rcases t with a|a
  · have u (w) : bit (sample w) (x i) ≠ 0 ↔ bit (sample w) (x i) = 1 :=
      ⟨fun h => (z w).resolve_left h,fun h e => nz (h.symm.trans e)⟩
    simp only [a,u]
    exact distance_symm _ _
  have u (w) : bit (sample w) (x i) ≠ 1 ↔ bit (sample w) (x i) = 0 :=
    ⟨fun h => (z w).resolve_right h,fun h e => nz (e.symm.trans h)⟩
  simp only [a,u]

end RR.Internal.Rounding
