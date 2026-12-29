import RR.ModelCubeBridge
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

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

variable {V : N M → Real M} {B U : Real M} {C : N M → N M → Prop}

def stamp (w h d : N M) := cp w (cp h d)

theorem stamp_cost (f : Fn M) (n w h d : N M)
    (u : ∀ i z, sectionAt w i z → Level h z) :
    cost f n (stamp w h d) = score (sectionAt w) h (pow d) (mask_value f n 0) := by
  have e : clipped w h = sectionAt w := by
    funext i z
    exact propext ⟨fun s => s.2,fun s => ⟨u _ _ s,s⟩⟩
  simp only [cost,stamp,width,height,lo_cp,hi_cp,e]

theorem stamp_scale (w h d : N M) : pow (scale (stamp w h d)) = volume h (pow d) := by
  simp only [scale,stamp,width,height,lo_cp,hi_cp,dyadic_volume]

theorem singleton_high (s : ∀ i z, C i z → Level h z)
    (a : Answer C (sectionAt w) d h (mesh m) k₀)
    (v : ∀ y, Responses C d h (mesh m) k₀ y → ∀ i, i < lo y →
      volume h (pow d) < stretch (answerScore f d h n y i) (precision m)) :
    pow (scale (stamp w h d)) < stretch (cost f n (stamp w h d)) (precision m) := by
  let y := tab 1 (fun _ => cp w 1)
  have len : lo y = 1 := lo_tab _ _
  have u (i) (p : i < lo y) : look y i = cp w 1 := by
    rw [len] at p
    exact look_tab (const_in _) p
  have b : 0 < lo y := by rw [len];exact next _
  have r : Responses C d h (mesh m) k₀ y := by
    refine ⟨?_,fun i p => ?_⟩
    · have e := one_term (weights_in y) b
      rw [weights,u _ b,hi_cp] at e
      exact tll (next _) e
    rw [entries,u _ p,lo_cp]
    exact a
  have e := v _ r _ b
  rw [answerScore,entries,u _ b,lo_cp] at e
  rw [stamp_scale,stamp_cost _ _ _ _ _ (fun i z t => s _ _ (a.2.1 i z t))]
  exact e

/-- A failing grid must either miss the indexed positive program entirely,
or strictly increase the normalized cost of a genuine successful payload
at every admissible answer on that grid. -/
def Separated (o : Op M) (B : Real M) (C : N M → N M → Prop) (f : Fn M)
    (d h m n : N M) :=
  ∃ k, k < pow (mesh m) ∧ MeshPoint C d h (mesh m) k ∧
    ∀ w, Answer C (sectionAt w) d h (mesh m) k →
      pow (scale (stamp w h d)) < stretch (cost f n (stamp w h d)) (precision m) ∧
      (Hits o B (cp m k) →
        ∃ y, Fires o B (cp m k) y ∧ stretch (cost f n (lo y)) (precision m) < pow (scale (lo y)) ∧
          stretch (cost f n (lo y)) (scale (stamp w h d)) <
            stretch (cost f n (stamp w h d)) (scale (lo y)))

theorem strict_compare (u : stretch a p < pow x) (v : pow y < stretch b p) :
    stretch a y < stretch b x := by
  apply strict_cancel (n:=p)
  rw [stretch_swap,stretch_swap b]
  have h := stretch_lt y u
  rw [scaled_pow] at h
  exact trans h (stretch_lt _ v)

theorem separated (s : ∀ i z, C i z → Level h z)
    (v : Defended o B f listLength V) (b : Gap C f (V m) d h m n (listLength m)) :
    Separated o B C f d h m n := by
  obtain ⟨k,a,p,u,t,_,r,e,c⟩ := b
  refine ⟨k,u,t,fun w h => ?_⟩
  have x := singleton_high (f:=f) (n:=n) s h (fun z b => (c z b).1)
  refine ⟨x,fun g => ?_⟩
  obtain ⟨y,z,i⟩ := v m n p a r e _ (listed_index u) g
  exact ⟨_,z,i,strict_compare i x⟩

theorem separated_grids (v : Defended o B f listLength V)
    (r : Missing B f listLength V a n h) (m d : N M)
    (u : n ≤ d) (b : extent (S n) h ≤ d) :
    ∃ F G i j, Inside F ∧ Inside G ∧ Lists (Level (S d)) (pow (S d)) F ∧
      Lists (Outside (S d) (plus n m)) (pow (plus (S d) (plus n m))) G ∧ a ≤ i ∧ i < n ∧
      Separated o B (testRow B (reader M) F G (ev a) (plus n m) i h)
        f (plus (S d) (plus n m)) h i j := by
  obtain ⟨F,G,p,q,x,y⟩ := grids_exist (S d) (plus n m)
  obtain ⟨i,j,z,t,c⟩ := r _ _ u b F G p q x y
  exact ⟨F,G,i,j,p,q,x,y,z,t,separated (fun _ _ s => s.1) v c⟩

end RR.Internal.Cubical
