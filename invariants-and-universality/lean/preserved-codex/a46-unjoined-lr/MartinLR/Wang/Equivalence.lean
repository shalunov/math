import MartinLR.Wang.Budget
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Wang
open MartinLR.Hyp RR.Internal
open IU8114.Finite
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

variable {o a z : Real M} {p q c d l h : Fn M} {u₁ u₂ : N M}
variable {B C L : Γ → N M} {Z : Γ → Real M}
open Computes

variable {H : N M}

/-- A candidate word need only match the real mark on the rows through
i. The true mark itself supplies membership in every stage class. -/
def safe (x o : Real M) (f : Fn M) (h i e w : N M) :=
  cp i (width h i e) ≤ lo w ∧ ∃ t, t < lo w ∧
    ¬Seen (oracle o x (sample w) i) e t ∧
      ¬Beaten f o i (width h i e) t (sample w) (sample w)

theorem safePC (u : TLe o x) (v : Computes (bit x) f) (H : N M) :
    Tri x (safe x o f H) := by
  intro p q c i e w
  have l := widthPC (kon H) i e
  apply (Check.le (i.pair l) w.left).both
  apply checkSome _ w.left
  have b := w.ap ident.left
  exact (seenLowerPC u b (i.ap ident.left) (e.ap ident.left) ident.right).neg.both
    (beatenPC u v (i.ap ident.left) (l.ap ident.left) ident.right b b).neg

theorem caught (r : Enumerates (printTest o x f) z)
    (p : Earliest o x a i e t) (q : First f o i (width H i e) t a) :
    OpenAt z H a := by
  let n := S (plus (plus i e) (plus t (cp i (width H i e))))
  have i' : i < n := ltS.mpr (ll (leP _ _) (leP _ _))
  have e' : e < n := ltS.mpr (ll (leQ _ _) (leP _ _))
  have t' : t < n := ltS.mpr (ll (leP _ _) (leQ _ _))
  have c : cp i (width H i e) < n := ltS.mpr (ll (leQ _ _) (leQ _ _))
  have b : Event o x f H i e n a := ⟨.inr c,t,t',p,q⟩
  refine ⟨Cyl a n,(emitted r _ _).mpr ?_,own _ _⟩
  have l : lo (Cyl a n) = n := lo_tab _ _
  unfold Paid
  rw [l]
  exact ⟨i,i',e,e',ev_increase b (refl _) (agreeCyl (sample_mem _))⟩

theorem first_halt (h : Halts (oracle o x a i) e) :
    ∃ t, Earliest o x a i e t := by
  have d : LocalPred M (HaltCert (oracle o x a i) e) := fun j =>
    (validD (RV.const _) j.lo).and
      (rowD j.lo (Num.const _) ((Num.const _).cp j.hi) (Num.const _))
  have u := min_spec (P:=HaltCert (oracle o x a i) e) d h
  exact ⟨_,u.1,fun ⟨t,l,v⟩ => u.2 _ l v⟩

theorem missed {P : Real M → Prop} (u : Inside f)
    (p : ∀ z, P z ↔ ∀ n, f (Cyl z n) ≠ 0) (g : Marks.Minimum (bits o) P a)
    (r : Enumerates (printTest o x f) z) (m : ¬OpenAt z H a) :
    Negative o x a (safe x o f H) := by
  intro i e
  constructor
  · intro b
    obtain ⟨t,v⟩ := stabilizes u p g i (width H i e)
    let n := S (plus t (cp i (width H i e)))
    let w := Cyl a n
    have l : lo w = n := lo_tab _ _
    have c : cp i (width H i e) ≤ n := .inr (ltS.mpr (leQ _ _))
    have k : t < n := ltS.mpr (leP _ _)
    refine ⟨w,?_,fits_cyl _ _ _ _⟩
    unfold safe
    rw [l]
    have h : Agree a (sample w) n := agreeCyl (sample_mem _)
    have d : Prev o i t a (sample w) := fun _ q _ => h _ (trans q k)
    refine ⟨c,t,k,?_,?_⟩
    · intro s
      obtain ⟨j,_,v⟩ := (seenLocal (local_oracle x d)).mpr s
      exact b ⟨j,v⟩
    exact fun v' => v.2 (beat_move d (fun _ l => (same_local c h _ l).symm) v')
  rintro ⟨w,⟨c,t,l,b,d⟩,h⟩ q
  have v : Prev o i t (sample w) a := fun j p g => h j (trans p l) (.inr g)
  have same : Same i (width H i e) (sample w) a := fun j p =>
    h _ (tll (row_lt _ p) c) (.inl (lo_cp _ _))
  have f' : First f o i (width H i e) t a :=
    ⟨fun j _ => (p a).mp g.1 j,fun u => d (beat_move v (fun _ j => (same _ j).symm) u)⟩
  obtain ⟨k,u⟩ := first_halt q
  have s : t ≤ k := (total _ _).resolve_right fun e =>
    b ((seenLocal (local_oracle x v)).mpr ⟨k,e,u.1⟩)
  exact m (caught r u (first_mono f' s (fun j _ => (p a).mp g.1 j)))

theorem hierarchy_le (h : Full o) (u : TLe o x) (m : Marks.RandomMark x (bits o) a) :
    TLe (columns o x) (join x a) ∧
      ∀ k, TLe (lower o (columns o x) k) (join x (lower o a k)) := by
  obtain ⟨r,P,⟨f,v,p⟩,g⟩ := m
  obtain ⟨z,d⟩ := represents (printPC u v).1
  obtain ⟨H,l⟩ := r _ z (printPC u v) d (cost h.1 u v d)
  have b := missed v.1 p g d l
  exact ⟨reduce h u (colPC x) (safePC u v H) (col_truth _ _ h) b,
    reduce_before h u (colPC x) (safePC u v H) (col_truth _ _ h) b⟩

/-- The ordered random minimum computes exactly the jump hierarchy,
simultaneously for the full array and the cuts before any specified row.
All tape lengths, row addresses and cut parameters belong to M. -/
theorem mark_hierarchy (h : Full o) (u : TLe o x) (m : Marks.RandomMark x (bits o) a) :
    degree (join x a) = degree (hierarchy o x) ∧
    ∀ k, degree (join x (lower o a k)) = degree (join x (lower o (columns o x) k)) := by
  have v := hierarchy_le h u m
  obtain ⟨_,P,p,q⟩ := m
  have w := minimum_le h u p q
  exact ⟨(degree_eq _ _).mpr ⟨join_le (base_le _ _) w.1,join_le (join_l _ _) v.1⟩,
    fun k => (degree_eq _ _).mpr ⟨join_le (join_l _ _) (w.2 k),join_le (join_l _ _) (v.2 k)⟩⟩

end MartinLR.Wang
