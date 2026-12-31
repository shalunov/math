import Edge.Event
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {F H : Real M → Prop}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

open Directed Directed.Design
variable {J : Real M → M.obj} {O : Real M} {d : Directed.Design M} {α : Fn M}
variable {b₀ : N M}

/-- This event is at *independent* input tapes R and Z, with one fixed
shared coin E. The partial label and both output programs are fixed. -/
def fresh (d : Directed.Design M) (O B P : Real M) (α : Fn M)
    (i j n b e k l m : N M) (E R Z : Real M) :=
  let s := d.seed B R Z
  Directed.ask s n ≠ b ∧ ∃ H, atom e P H R ∧ clean e P α k H ∧
    Trial (Difference (d.prime (cp n b)) H) (join O (leftAt s i)) (join O (d.rightAt s j)) l m E

theorem attempt_fresh (a : attempt d O B P α i j n b₀ e k l m R Z X) :
    fresh d O B P α i j n b₀ e k l m X R Z := by
  obtain ⟨L,r,S₀,s,T,h,H,u,U,v,V,w,z,p,q⟩ := a
  have g : d.seed B R Z = ⟨B,L,S₀⟩ := by
    rw [seed,Program.readout_exact r,Program.readout_exact s]
  have t : d.right ⟨B,L,S₀⟩ = T := Program.readout_exact h
  unfold fresh
  rw [g]
  refine ⟨z,H,u,p,U,V,v,?_,q⟩
  rw [rightAt,t]
  exact w

/-- From a positive event at independent fair inputs, fix one shared
coin before doing any analysis of the label and chart. -/
theorem fixed_coin (ad : AD M) {F : Real M → Prop} (f : Region M F)
    (z : ¬AE (fun Y => ¬ F Y)) :
    ∃ E, ¬AE (fun Z => AE (fun R => ¬F (join R (join Z E)))) := by
  apply Classical.byContradiction
  intro h
  have a : Region M (fun Y => AE (fun R => ¬F (join R Y))) := by
    intro Γ A y b
    apply aeD (P:=fun z R => ¬ F (join R (y z)))
    exact (f ((RV.view (IU823FO.V.last A.up.up)).join b.up.up.up)).neg
  apply z
  apply fubini_in true ad (P:=fun Y => ¬ F Y) (fun y => (f y).neg)
  exact fubini_in true ad a (certain fun E => not_not.mp fun v => h ⟨E,v⟩)

/-- A concrete independently sampled counterexample to the inactive
group lemma, with a pointwise atomless sublaw and a fixed shared coin. -/
def obstruction (d : Directed.Design M) (O B P : Real M) (i j : N M) :=
  ∃ n b e k l m α E, (b = 0 ∨ b = 1) ∧
    Computes (bit P) α ∧ diffuse (d.sampler (cp n b)) α ∧
    (∀ Y t, Thin (fun R => atom e P Y R ∧ clean e P α k Y) t) ∧
    ¬AE (fun Z => AE (fun R => ¬fresh d O B P α i j n b e k l m E R Z))

theorem actual_or_fresh (ad : AD M) (h : High J P C) (p : TLe C O) (g : TLe B O)
    (r : Root J P O R) (w : b₀ = 0 ∨ b₀ = 1)
    (a : diffuse (d.sampler (cp n b₀)) α) (u : Computes (bit P) α) (i j e k l m : N M) :
    AE (fun Z => AE (fun E => ¬attempt d O B P α i j n b₀ e k l m R Z E)) ∨
    obstruction d O B P i j := by
  obtain ⟨D,v,c⟩ := joint_presented d (h.1.trans p) g u i j n b₀ e k l m
  by_cases z : AE (fun Y => ¬lim D Y)
  · left
    have q : ∀ t, Thin (lim D) t := fun t => (z t).sub fun _ f y => y f
    apply (actual_sections ad h p r v q).mono
    intro Z s
    apply s.mono
    intro E t x
    exact t ((c _).mpr ((joint_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr x))
  right
  obtain ⟨E,y⟩ := fixed_coin ad (limR v) z
  refine ⟨n,b₀,e,k,l,m,α,E,w,u,a,?_,?_⟩
  · intro Y t
    by_cases x : clean e P α k Y
    · exact (clean_atom x t).sub fun _ p => p.1
    exact empty_price (fun _ p => x p.2) t
  intro s
  apply y
  apply s.mono
  intro Z t
  apply t.mono
  intro V b l'
  exact b (attempt_fresh ((joint_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp ((c _).mp l')))
end Edge
