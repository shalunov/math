import Directed.JointCut
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000

def tile (F : Real M → Real M) (w : N M) (x : Real M) :=
  Agree (sample w) (F x) (lo w)

theorem tileD (g : MapD F) : ChoiceDef M (tile F) :=
  fun w x => agreeD (sampleD w) (g x) w.lo

theorem small_tile (ad : AD M) (g : MapD F)
    (e : AE (fun x => F x ≠ Y)) (n : N M) :
    ∃ w, Agree (sample w) Y (lo w) ∧ Thin (tile F w) n := by
  let P := fun i x => bit (F x) i ≠ bit Y i
  have d : ChoiceDef M P :=
    fun i x => ((bitD (g x) i).eq (bitD (RV.const Y) i)).neg
  obtain ⟨U,C,a,t⟩ := open_rows ad d (S n)
  obtain ⟨V,j,q⟩ := a.either (e (S n))
  let L := fun i x => stage V n i x ∨ ∃ k, k < i ∧ stage C k i x
  have l : ChoiceDef M L := by
    intro Γ A _ _ i x
    apply IU823FO.D.or (stageD (RV.const V) (Num.const _) i x)
    apply IU823FO.D.exN
    let k := Num.norm (IU823FO.V.last A)
    exact (k.lt i.up).and (stageD (RV.const C) k i.up x.up)
  have c (i) : Local i (L i) := by
    rintro x y h (u|⟨k,s,v⟩)
    · exact .inl (stageL _ _ _ _ _ h u)
    exact .inr ⟨k,s,stageL _ _ _ _ _ h v⟩
  have h i j (p : i ≤ j) x : L i x → L j x := by
    rintro (u|⟨k,s,v⟩)
    · exact .inl (stage_mono p _ u)
    exact .inr ⟨k,tll s p,stage_mono p _ v⟩
  have y (x) : ∃ i, L i x := by
    by_cases b : OpenAt V n x
    · obtain ⟨i,v⟩ := (covered ..).mp b
      exact ⟨_,.inl v⟩
    have p : F x ≠ Y := fun r => b (q x (.inr (not_not.mpr r)))
    obtain ⟨k,s⟩ := not_forall.mp (mt (Real.by_bit (r:=F x) (s:=Y)) p)
    obtain ⟨m,v⟩ := (covered ..).mp ((t x (fun f => b (q x (.inl f))) k).mp s)
    exact ⟨plus (S k) m,.inr ⟨k,tll (next _) (leP _ _),stage_mono (leQ _ _) _ v⟩⟩
  obtain ⟨i,m⟩ := bounded_stage l c h y
  let w := Cyl Y i
  have z : lo w = i := lo_tab _ _
  have p : Agree (sample w) Y (lo w) := (sample_mem w).same (own Y i)
  refine ⟨w,p,V,j,?_⟩
  intro x u
  apply Classical.byContradiction
  intro b
  obtain ⟨k,s,v⟩ := (m x).resolve_left fun d => b (stage_open x d)
  have r := (t x (fun f => b (q x (.inl f))) k).mpr (stage_open x v)
  have o : k < lo w := by rwa [z]
  exact r ((u k o).symm.trans (p k o))

/-- Quantitative rectangle inequality, tested using arbitrary internal
source cylinders and observation cylinders. A cost of l permits a
density factor of two to the power l. -/
def JointCap (F : Real M → Real M) (D : Real M → Prop) (l : N M) :=
  ∀ w b, Thin (tile F w) (plus b l) →
    ∀ X m, Thin (onBlock (fun x => D x ∧ tile F w x) X m) (plus b m)

theorem cap_null (ad : AD M) (g : MapD F) (d : Region M D)
    (a : ∀ Y, AE (fun x => F x ≠ Y)) (v : JointCap F D l) :
    AE (fun x => ¬D x) := by
  let H := fun w x => ¬ (D x ∧ tile F w x)
  have q : ChoiceDef M H := fun w x => ((d x).and (tileD g w x)).neg



  have each (w) (p : Thin (tile F w) (plus (S 1) l)) : AE (H w) := by
    intro b
    apply Thin.sub _ (fun _ h => not_not.mp h)
    apply from_closed ad (fun x => (d x).and (tileD g (Num.const w) x))
    intro W f
    apply closed_gap (b:=1)
    intro X m
    have t := prefix_cut ((v w (S 1) p X m).sub
      (Q:=onBlock (fun x => ¬OpenAt W 0 x) X m) (fun x y => ⟨y.1,f x y.2⟩))
    obtain ⟨n,u,r,a⟩ := t
    refine ⟨n,u,r,?_⟩
    let x := amt (leftIn W n) X m n
    let y := amt universeSet X m n
    change stretch x (S 1) ≤ y at a
    change plus (stretch x 1) y ≤ stretch y (S 0)
    rw [stretch_s] at a
    rw [stretch_s,stretch_zero]
    exact monoL _ (ll (leP _ _) a)
  let L := fun w x => Thin (tile F w) (plus (S 1) l) → H w x
  have r : ChoiceDef M L := fun i x => (thinD (tileD g) i _).imp (q i x)
  have o (w) : AE (L w) := by
    by_cases h : Thin (tile F w) (plus (S 1) l)
    · exact (each w h).mono fun _ y _ => y
    exact (random_ae (sample w)).mono fun _ _ t => (h t).elim
  apply (all_fair ad r o).mono
  intro x h e
  obtain ⟨w,p,t⟩ := small_tile ad g (a (F x)) (plus (S 1) l)
  exact h w t ⟨e,p⟩

end Predictor

end Directed
