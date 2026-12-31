import CohenAssembly.Residual
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenAssembly
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
open CohenInternal
open RR.Internal.Listing.Lottery.Shift
variable {a₀ b₀ u₀ p₀ : N M} {α β γ δ ε ζ η : Fn M}
variable {X Y Z : Γ → Real M} {I J K₀ H L Q T : Γ → N M} {p : N M}

theorem passD (u : Stages y P) (B : Real M) (n : Num C I) (p : Num C J) :
    D C (fun z => passes P (I z) B (J z)) := by
  apply D.allN;apply D.exN
  let r := (Num.norm (IU823FO.V.last C)).up
  exact stageVarD u (n.up.up.cp (p.lo.up.up.cp (p.hi.up.up.cp r)))
    (Num.norm (IU823FO.V.last _)) (RV.const _)

theorem chosenD (u : Stages y P) (B : Real M) (n : Num C I) (w : Num C J) :
    D C (fun z => chooseFirst P (I z) B (J z)) := by
  apply D.exN
  let p := Num.norm (IU823FO.V.last C)
  apply D.and _ (p.lo.eq w.up)
  apply D.and (passD u _ n.up p)
  apply D.allN
  let i := Num.norm (IU823FO.V.last C.up)
  exact (i.lt p.up).imp (passD u _ n.up.up i).neg

theorem thickD (e d a : N M) (B : Real M) (c : N M) (l : Num C L)
    (w : Num C I) (m : Num C J) (v : Num C K₀) :
    D C (fun z => thick e d a B c (L z) (I z) (J z) (K₀ z)) := by
  apply D.allR
  let x := RV.view (IU823FO.V.last C)
  exact (inCylD x v.up).imp (holeD _ _ _ _ _ l.up w.up m.up x).neg

def live (e d a : N M) (B : Real M) (c n : N M) (G : Real M) :=
  ∃ j w u m, chooseFirst (projection e d a c) (cp n j) B w ∧
    finer u w ∧ thick e d a B c (plus n (S j)) w m u ∧ InCyl G u

theorem liveD (e d a : N M) (B : Real M) (c : N M) : ChoiceDef M (live e d a B c) := by
  intro Γ C I X n x
  apply D.exN;apply D.exN;apply D.exN;apply D.exN
  let j := (Num.norm (IU823FO.V.last C)).up.up.up
  let w := (Num.norm (IU823FO.V.last C.up)).up.up
  let u := (Num.norm (IU823FO.V.last C.up.up)).up
  let m := Num.norm (IU823FO.V.last C.up.up.up)
  exact (chosenD (projection_stages _ _ _ _) B (n.up.up.up.up.cp j) w).and
    ((finerD u w).and ((thickD _ _ _ _ _ (n.up.up.up.up.add j.s) w m u).and
    (inCylD x.up.up.up.up u)))

theorem live_open (e d a : N M) (B : Real M) (c n : N M) : Overt (live e d a B c n) := by
  rintro G ⟨j,w,u,m,v,r,h,f⟩
  exact ⟨lo u,fun y b => ⟨j,w,u,m,v,r,h,f.transfer b⟩⟩

def typical (e d a : N M) (B : Real M) (c : N M) (G : Real M) :=
  (∀ l w m i, regular (row e d a B c l w m i) G) ∧
  (∀ l w m, regular (hole e d a B c l w m) G) ∧
  ∀ n, regular (live e d a B c n) G

theorem residual_typical (e d a : N M) (B : Real M) (c : N M) :
    residual (typical e d a B c) :=
  (regular_rows _ _ _ _ _).and ((regular_holes _ _ _ _ _).and
    (regular_all (liveD _ _ _ _ _) (live_open _ _ _ _ _)))

theorem typical.promote (q : typical e d a₀ B k G) (b : InCyl G w)
    (p : large e d a₀ B G l w m k) :
    ∃ u, finer u w ∧ thick e d a₀ B k l w m u := by
  have no : ¬hole e d a₀ B k l w m G := by
    rintro ⟨i,r,g⟩
    exact g G (same _ _) (p i)
  obtain ⟨j,h⟩ := (q.2.1 l w m).resolve_left no
  refine ⟨_,finer.cyl b (leP _ j),?_⟩
  exact fun x s => h x ((agreeCyl s).mono (leQ _ _))

theorem typical.accept (q : typical e d a₀ B k G) (p : live e d a₀ B k n G) :
    ∃ j w m, chooseFirst (projection e d a₀ k) (cp n j) B w ∧ InCyl G w ∧
      large e d a₀ B G (plus n (S j)) w m k := by
  obtain ⟨j,w,u,m,h,v,b,a⟩ := p
  exact ⟨j,w,m,h,v.down a,fun i => (q.1 _ _ _ i).resolve_right (fun r => b G a ⟨i,r⟩)⟩

theorem typical.cover (q : typical e d a₀ B k G)
    (h : ∀ j, InCyl G j → ∃ w, candidate e d a₀ B k (cp n j) w) :
    live e d a₀ B k n G := by
  apply (q.2.2 n).resolve_right
  rintro ⟨i,b⟩
  obtain ⟨w,g⟩ := h _ (own G i)
  obtain ⟨v,z⟩ := first_exists (projection_stages _ _ _ _) ((projection_iff _ _ _ _ _ _ _).mpr g)
  have t := (projection_iff _ _ _ _ _ _ _).mp (chosen_passes z)
  simp only [candidate,rankCost,lo_cp,hi_cp] at t
  obtain ⟨a,u,m,c,p⟩ := t
  have r := sample_mem u
  exact b _ (agreeCyl (a.down (c.down r))) ⟨_,_,_,_,z,c,p,r⟩

end CohenAssembly
