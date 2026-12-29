import RR.ModelCubeAverage
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

def cut (f : Fn M) (d m n i x : N M) :=
  look x i = cp (stretch m n) 0 ∨ average f d n x i < corner x i

theorem cutD (v : Inside f) (d m n : N M) : SeqDef M (cut f d m n) :=
  fun i x => ((x.look i).eq (Num.const _)).or ((averageD v _ _ x i).lt (cornerD x i))

theorem cut_sides (f : Fn M) (d n : N M) (b : 0 < m) :
    Sides d (stretch m n) (cut f d m n) := by
  intro i _ x _
  refine ⟨fun e c => ?_,fun e => .inl e⟩
  rcases c with c|c
  · exact nlt (.inl (cp_inj (c.symm.trans e)).1) (tll b (Radius.grows _ _))
  rw [corner,e,lo_cp] at c
  exact lt0 _ c

theorem mean_crossing (v : Inside f) (f₀ : MapsBox f d m) (h : a < d)
    (c : cell d (stretch m n) x) (r : Cross d (stretch m n) (cut f d m n) a x) :
    average f d n x a ≤ plus (S (corner x a)) (times m d) ∧
    corner x a ≤ plus (average f d n x a) (times m d) := by
  obtain ⟨y,z,u,w,p,q,e,t⟩ := r
  constructor
  · refine ll (average_compare v f₀ c h (sub_refl _ _) p) (monoL _ ?_)
    have l : average f d n y a ≤ corner y a := by
      rcases e with e|e
      · rw [corner,e,lo_cp];exact average_cap v f₀ u h
      exact .inr e
    apply ll l
    rcases sub_corner p h with j|j
    · rw [j];exact .inr (next _)
    exact .inl j
  refine ll ?_ (average_compare v f₀ w h q (sub_refl _ _))
  have l : corner z a ≤ average f d n z a :=
    (total _ _).resolve_right (fun e => t (.inr e))
  refine ll ?_ l
  rcases sub_corner q h with j|j
  · exact .inl j.symm
  rw [j];exact .inr (next _)

/-- Fine box coordinates are scaled by 2^n. A single shared shift is used for
all entries of each response. The unnormalized error is independent of n. -/
theorem discrete_brouwer (v : Inside f) (f₀ : MapsBox f d m) (b : 0 < m) (n : N M) :
    ∃ x, cap d (stretch m n) d x ∧ ∀ i, i < d →
      average f d n x i ≤ plus (S (corner x i)) (times m d) ∧
      corner x i ≤ plus (average f d n x i) (times m d) := by
  obtain ⟨x,c,u⟩ := discrete_miranda (cutD v d m n) (cut_sides _ _ _ b)
    (tll b (Radius.grows _ _))
  exact ⟨x,c,fun _ h => mean_crossing v f₀ h c.1 (u _ h)⟩

def Barycenter (f z : Fn M) (d m n : N M) :=
  (∀ t, t < pow n → Box d m (z t)) ∧
  ∀ i, i < d → ∀ t, t < pow n →
    let a := accum (fun u => f (cp (z u) i)) (pow n)
    let b := stretch (look (z t) i) n
    a ≤ plus b (ev (pow n)) ∧ b ≤ plus a (ev (pow n))

theorem rounded_span (x n : N M) (b : t < pow n) :
    stretch (down n (plus x t)) n ≤ plus x (pow n) ∧
    x ≤ plus (stretch (down n (plus x t)) n) (pow n) := by
  have e := down_spec n (plus x t)
  rw [up_unit] at e
  exact ⟨ll e.1 (monoR _ (.inr b)),ll (leP _ _) (.inr e.2)⟩

/-- A common dyadic mixture of responses at grid points all within two
mesh intervals of their barycenter. No continuity or selection assumption. -/
theorem barycenter (v : Inside f) (f₀ : MapsBox f d m) (b : 0 < m)
    (l : times m d < pow n) : ∃ z, Inside z ∧ Barycenter f z d m n := by
  obtain ⟨x,c,u⟩ := discrete_brouwer v f₀ b n
  refine ⟨rounded d n x,graph_exists (roundedD _ _ (Num.const _) (Num.norm (V.root _))),
    fun _ r => rounded_box c.1 r,fun i h t r => ?_⟩
  change average f d n x i ≤ plus (stretch (look (rounded d n x t) i) n) (ev (pow n)) ∧
    stretch (look (rounded d n x t) i) n ≤ plus (average f d n x i) (ev (pow n))
  rw [look_round h,ev,← add_assoc,← add_assoc]
  have a := rounded_span (corner x i) n r
  have q := u i h
  constructor
  · rw [sp,← ps] at q
    exact ll q.1 (sum_mono a.2 (Sle.mpr l))
  exact ll a.1 (monoL _ (ll q.2 (monoR _ (.inr l))))

end RR.Internal.Cubical
