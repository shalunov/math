import RR.ModelIndexTail
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Joint Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {x : Γ → Real M}
variable {R T E : Real M} {p : Op M} {k n d h : N M} {f g : Fn M}
variable {F U C : N M → N M → Prop}

def Far (E : Real M) (f g : Fn M) (k h i w : N M) :=
  Level h w ∧ stage E k h (sample (f (lo (g i))))

theorem farD (E : Real M) (a : Inside f) (b : Inside g) (k h : N M) :
    SeqDef M (Far E f g k h) := fun i w =>
  (levelD (Num.const _) w).and (stageD (RV.const _) (Num.const _) (Num.const _)
    (sampleD ((FnV.fixed a).call ((FnV.fixed b).call i).lo)))

theorem far_cost (e : Small E) (a : Inside f) (b : Inside g) (k : N M)
    (t : Lists (Level d) (pow d) f) (j : Lists (Outside d n) (pow (plus d n)) g)
    (l : h ≤ d) :
    stretch (gridSize (Far E f g k h) (pow (plus d n))) k ≤ stretch (pow (plus d n)) h := by
  let P := Far E f g k h
  let G := fun z => cp (cp (f (lo (g (lo z)))) (hi (g (lo z)))) (hi z)
  let i := Num.norm (V.root M)
  have r := (FnV.fixed b).call i.lo
  have v : Inside G := graph_exists ((((FnV.fixed a).call r.lo).cp r.hi).cp i.hi)
  have y := copy_count (hit_pred E k d) (size_card (stageR E k d) d) n
  have c := copy_count (P:=Copies (Hit E k d) n) (by
    intro Γ A z u
    apply D.exN
    apply D.exN
    let x := (Num.norm (V.last A)).up
    let w := Num.norm (V.last A.up)
    exact (u.up.up.eq (x.cp w)).and ((hit_pred E k d x).and (levelD (Num.const _) w))) y h
  have o : LocalPred M (Pairs P (pow (plus d n))) := SeqDef.row (pairsD (farD E a b k h)) _
  have z := counted o (pairs_bound (n:=h) (fun _ _ q => q.1) _)
  have s := stretch_mono h (stretch_mono n ((small_iff _).mp e k d))
  rw [stretch_swap _ k n,stretch_swap _ k h,show stretch (pow d) n = pow (plus d n) from
    (stretch_assoc 1 d n).symm] at s
  apply ll (stretch_mono _ (z.le c v ?_ ?_)) s
  · rintro _ ⟨i,w,rfl,u,y₁,y₂⟩
    obtain ⟨x,q,m,o,p⟩ := j.has u
    simp only [G,hi_cp,lo_cp,m] at y₂ ⊢
    exact ⟨_,_,rfl,⟨_,_,rfl,⟨_,(level_iff _ _).mp (t.has o),stage_mono l _ y₂⟩,p⟩,y₁⟩
  rintro _ _ ⟨i,w,rfl,u,_⟩ ⟨x,y,rfl,q,_⟩ r₀
  obtain ⟨s,v,m,o,_⟩ := j.has u
  obtain ⟨b,c,p,g,_⟩ := j.has q
  simp only [G,lo_cp,hi_cp,m,p] at r₀
  obtain ⟨r₁,rfl⟩ := cp_inj r₀
  obtain ⟨r₂,rfl⟩ := cp_inj r₁
  have w₀ := t.1 _ _ o g r₂
  rw [j.1 _ _ u q (by rw [m,p,w₀])]

theorem grid_card (a : SeqDef M F) (l : ∀ i w, F i w → Level h w) (n : N M) :
    Card (Pairs F n) (gridSize F n) := counted (SeqDef.row (pairsD a) n) (pairs_bound l n)

theorem grid_union (a : SeqDef M F) (b : SeqDef M U) (c : SeqDef M C)
    (l : ∀ i w, F i w → Level h w) (u : ∀ i w, U i w → Level h w)
    (v : ∀ i w, C i w → Level h w)
    (p : ∀ i w, i < n → F i w → U i w ∨ C i w)
    (x : stretch (gridSize U n) (S k) ≤ stretch n h)
    (y : stretch (gridSize C n) (S k) ≤ stretch n h) :
    stretch (gridSize F n) k ≤ stretch n h := by
  have z := union_count (grid_card a l n) (grid_card b u n) (grid_card c v n)
    (SeqDef.row (pairsD b) _) (SeqDef.row (pairsD c) _) (by
      rintro _ ⟨i,w,rfl,t,s⟩
      exact (p i w t s).imp (fun r => ⟨_,_,rfl,t,r⟩) (fun r => ⟨_,_,rfl,t,r⟩))
  apply ll (stretch_mono k z)
  rw [stretch_add]
  have w := sum_mono x y
  rw [stretch_s,stretch_s,add_swap] at w
  exact (total _ _).resolve_right fun r => nlt w (tll (strictR _ r) (monoL _ (.inr r)))

end RR.Internal.Rounding
