import J821Approx
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

open IU823FO.Machine (Smallest least)
def minim (P : N M → Prop) := pick 0 (Smallest P)
theorem minD {P : Γ → N M → Prop} (d : Family A P) :
    Num A (fun a => minim (P a)) := by
  apply Num.pick
  apply D.and d
  apply D.allN
  exact ((Num.norm (V.last A.up)).lt (Num.norm (V.last A)).up).imp d.up.neg

theorem min_spec {P : N M → Prop} (p : LocalPred M P) (e : ∃ i, P i) :
    Smallest P (minim P) := by
  obtain ⟨i,r⟩ := least (P:=P) (p (Num.norm (V.root M))) e
  rw [minim,pick_spec r (fun _ k => k.eq r)]; exact r

def ExactMask (t n : N M) (P : Real M → Prop) :=
  ∀ w, Mask t w ↔ slice P n w
variable {t n j : N M} {P : Real M → Prop}
theorem exact_mask (h : Region M P) (n : N M) : ∃ t, ExactMask t n P := by
  obtain ⟨m,b⟩ := (size_card h n).bounded
  let f := fun w => if slice P n w then (1:N M) else 0
  have g : Inside f := graph_exists (Num.cond
    (sliceD h (Num.const _) (Num.norm (V.root _))) (Num.const _) (Num.const _))
  refine ⟨tab m f,fun w => ?_⟩
  rw [Mask,lo_tab]
  by_cases l : w < m
  · rw [look_tab g l]
    by_cases p : slice P n w <;> simp [l,p,f,nz]
  exact iff_of_false (fun e => l e.1) (fun e => l (b _ e))
theorem ExactMask.bans (h : ExactMask t n P) (l : Local n P) (a : Real M) :
    Banned t a ↔ P a := by
  constructor
  · rintro ⟨w,r,c⟩
    obtain ⟨b,rfl,u⟩ := (h w).mp r
    exact l _ _ (agreeCyl c) u
  · exact fun p => ⟨_,(h _).mpr ⟨a,rfl,p⟩,own _ _⟩
theorem scale_le {b : N M} (h : stretch b j ≤ pow n) (k : N M) :
    stretch (stretch b k) j ≤ pow (plus n k) := by
  rw [stretch_swap, pow, stretch_assoc]
  exact stretch_mono _ h
theorem ExactMask.legal (h : ExactMask t n P) (p : Region M P)
    (l : Local n P) (u : stretch (size P n) j ≤ pow n) : Legal t j := by
  apply (bound_iff _ _).mpr
  intro m
  rcases total n m with e|e
  · obtain ⟨k,rfl⟩ := apart e
    let r := stage (finiteOpen t) j (plus n k)
    change stretch (size r _) j ≤ _
    have d : ∀ a, r a → P a := fun a g =>
      (h.bans l a).mp ((finiteOpen_eq _ _ _).mp (stage_open _ g))
    apply ll (stretch_mono _ (size_mono (stageR _ _ _) p _ d))
    rw [size_scale p l]
    exact scale_le u _
  · have z : ∀ w, ¬Hit (finiteOpen t) j m w := by
      rintro _ ⟨_,_,w,r,v,_⟩
      obtain ⟨_,rfl,_⟩ := (h _).mp ((finiteOpen_mark _ _ _).mp v)
      rw [Cyl,lo_tab] at r
      exact nlt r e
    rw [charge,(Card.zero z).value,zero_stretch]
    exact zle _
end IU821FO
