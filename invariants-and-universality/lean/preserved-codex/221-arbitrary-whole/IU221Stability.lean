import IU221Fusion
open IU16410 IU823FO IU821FO IU222FO
noncomputable section
namespace IU221FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}
variable {I e a Y F H : M.obj}

def CatData (I e a F : M.obj) (s : Fn M) (U : Real M) :=
  Inside s ∧ Dense U ∧ ∀ x, AllOpen U x →
    Good s x ∧ Complete (answer s x) (cell I e a F x)

theorem regular_lists (ad : AD M) (p : Partition M Y) (f : Into M I Y F) (e a : M.obj) :
    ∃ s U, CatData I e a F s U := by
  obtain ⟨R,t⟩ := table_exists p f e a
  obtain ⟨s,h,w⟩ := cat_strategy ad t.2.1
  obtain ⟨B,d,c⟩ := (both_banks h).2
  refine ⟨s,B,h,d,fun x hx => ⟨c x hx,(t.2.2 _ _).mp ?_⟩⟩
  have u := w _ _ (left_in h x) (right_in h x) (follows_II h x)
  rwa [reads_input h (c x hx)] at u

def Match (s : Fn M) (n : N M) (x y : Real M) :=
  ∀ j b, Mark (answer s x) (cp 0 j) b ↔ Mark (answer s y) (cp n j) b

variable {s : Fn M} {U : Real M} {r t : Real M} {n : N M}

theorem matchD (h : Inside s) (d : Num A i) (u : RV A x) (v : RV A y) :
    D A (fun p => Match s (i p) (x p) (y p)) := by
  apply D.allN; apply D.allN
  let l := (Num.norm (V.last A)).up
  let m := Num.norm (V.last A.up)
  exact (markD (answerD h u.up.up) ((Num.const _).cp l) m).iff
    (markD (answerD h v.up.up) (d.up.up.cp l) m)

theorem match_iff (h : CatData I e a F s U) (p : Partition M Y) (f : Into M I Y F)
    (u : AllOpen U r) (v : AllOpen U t) :
    (∃ n, Match s n r t) ↔ cell I e a F r = cell I e a F t := by
  obtain ⟨x,hx,c⟩ := (h.2.2 r u).2.1 0
  constructor
  · rintro ⟨n,g⟩
    obtain ⟨y,hy,q⟩ := (h.2.2 t v).2.1 n
    have z : Item (answer s t) n x := fun j b => (g j b).symm.trans (hx j b)
    rw [item_unique hy z] at q
    exact disjoint p (cell_mem f e a r) (cell_mem f e a t) c q
  · intro g
    rw [g] at c
    obtain ⟨n,hn⟩ := (h.2.2 t v).2.2 x c
    exact ⟨n,fun j b => (hx j b).trans (hn j b).symm⟩

theorem apart (h : CatData I e a F s U) (u : AllOpen U r) (v : AllOpen U t)
    (ne : ¬ Match s n r t) :
    ∃ k, ∀ x y, Agree r x k → Agree t y k → ¬ Match s n x y := by
  obtain ⟨j,q⟩ := not_forall.mp ne
  obtain ⟨b,bad⟩ := not_forall.mp q
  obtain ⟨m,hm⟩ := stable_bit h.1 (h.2.2 r u).1 (cp (cp 0 j) b)
  obtain ⟨l,hl⟩ := stable_bit h.1 (h.2.2 t v).1 (cp (cp n j) b)
  refine ⟨plus m l,fun x y a d e => bad ?_⟩
  have g := e j b
  unfold Mark at g ⊢
  rw [← bit_one,← bit_one,← hm _ (a.mono (leP _ _)),← hl _ (d.mono (leQ _ _)),
    bit_one,bit_one]
  exact g

/-- A bound on rows and a (later) bit position after which they are shared. -/
def Tied (n k : N M) (r t : Real M) :=
  ∀ i, k ≤ i → lo i < n → bit r i = bit t i

def Breaks (s : Fn M) (U : Real M) (n w v : N M) :=
  Ext (lo w) (lo v) ∧ Ext (hi w) (hi v) ∧ lo (lo v) = lo (hi v) ∧
    ∀ x y, InCyl x (lo v) → InCyl y (hi v) →
      OpenAt U n x ∧ OpenAt U n y ∧ ¬ Match s n x y ∧
      ∀ i, lo (lo w) ≤ i → i < lo (lo v) → lo i < n → bit x i = bit y i

theorem breaksD (h : Inside s) (U : Real M) : NextDef M (Breaks s U) := by
  intro Γ A i j k a b c
  unfold Breaks
  repeat' first | with_reducible apply extD | with_reducible apply matchD h | jl1

theorem break_step (h : CatData I e a F s U) {w : N M}
    (same : lo (lo w) = lo (hi w)) (u : AllOpen U r) (v : AllOpen U t)
    (hr : InCyl r (lo w)) (ht : InCyl t (hi w)) (tied : Tied n (lo (lo w)) r t)
    (ne : ¬ Match s n r t) : ∃ z, Breaks s U n w z := by
  obtain ⟨k,sep⟩ := apart h u v ne
  obtain ⟨i,hi'⟩ := openO _ _ r (u n)
  obtain ⟨j,hj⟩ := openO _ _ t (v n)
  let m := plus (plus k (S (lo (lo w)))) (plus i j)
  have lt : lo (lo w) < m := Sle.mp (ll (leQ _ _) (leP _ _))
  refine ⟨cp (Cyl r m) (Cyl t m),?_⟩
  simp only [Breaks,lo_cp,hi_cp,show lo (Cyl r m) = m from lo_tab _ _,
    show lo (Cyl t m) = m from lo_tab _ _]
  refine ⟨ext_cyl hr lt,ext_cyl ht (same ▸ lt),trivial,fun x y hx hy => ?_⟩
  have a := agreeCyl hx
  have b := agreeCyl hy
  have km : k ≤ m := ll (leP _ _) (leP _ _)
  refine ⟨hi' x (a.mono (ll (leP _ _) (leQ _ _))),hj y (b.mono (ll (leQ _ _) (leQ _ _))),
    sep _ _ (a.mono km) (b.mono km),fun l f g d => ?_⟩
  exact (a l g).symm.trans ((tied l f d).trans (b l g))

end IU221FO
