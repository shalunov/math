import ReadDistances1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators


variable {U P A₁ I δ Z e o : S.{u}} {α : Type (u+2)} [AddCommGroup α]
    {μ : AddGroupNorm α}

variable (p : Evaluation V N U P e A₁ I Z δ μ)

def OpenCode (U δ Z O t d : S.{u}) :=
  ∀ a ∈ d, ∃ n ∈ O, t ∈ n ∧ ∃ k ∈ O, ∀ b ∈ U, below δ Z a b (pairSet n k) → b ∈ d

theorem belowD (hd : δ ∈ V) (hz : Z ∈ V)
    (a : T c R x) (b : T c R y) (t : T c R z) :
    D c R (fun r => below δ Z (x r) (y r) (z r)) :=
  (con c hz).some (((con c hd).edge (a.wk.pair b.wk) (var c)).and (t.wk.mem (var c)))

include p in
theorem openD (c : Frame V m) (h : T c R x) :
    D c R (fun r => OpenCode U δ Z O (N.tick 0) (x r)) :=
  h.all ((con c p.omega).some (((con c (c.down p.omega (N.mem 0))).mem (var c)).and
    ((con c p.omega).some ((con c p.space).all
      ((belowD p.distance p.values (var c).wk.wk.wk (var c)
        ((var c).wk.wk.pair (var c).wk)).imp ((var c).mem h.wk.wk.wk.wk))))))

def Neighborhoods (d : S.{u}) :=
  ∀ a ∈ d, ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ U, gap p a b < ε → b ∈ d

theorem openIff (h : Normalize.sub d U) :
    OpenCode U δ Z O (N.tick 0) d ↔ Neighborhoods p d := by
  constructor
  · intro r a ha
    obtain ⟨n,hn,pos,k,hk,b⟩ := r a ha
    obtain ⟨i,e⟩ := N.enum _ hn
    obtain ⟨j,f⟩ := N.enum _ hk
    have q := (N.lt _ _).mp ((PSet.Mem.congr_right e).mp pos)
    refine ⟨dyad i j,by unfold dyad; positivity,fun x hx v => b _ hx ?_⟩
    obtain ⟨t,ht,u,z⟩ := (readsBelow p (h _ ha) hx i j).mpr v
    exact ⟨_,ht,u,(PSet.Mem.congr_left (pairSet_congr e f)).mpr z⟩
  intro u x hx
  obtain ⟨ε,b,s⟩ := u _ hx
  obtain ⟨n,k,hn,_,q⟩ := dyadBetween le_rfl b
  exact ⟨_,N.mem n,(N.lt _ _).mpr hn,_,N.mem k,fun y hy z => s _ hy
    (((readsBelow p (h _ hx) hy n k).mp z).trans q)⟩

def Top (o : S.{u}) :=
  o ∈ V ∧ ∀ d, d ∈ o ↔ d ∈ V ∧ Normalize.sub d U ∧ Neighborhoods p d

theorem topology (p : Evaluation V N U P e A₁ I Z δ μ) (c : Frame V m) :
    ∃ o, Top p o := by
  obtain ⟨S,hS,g⟩ := c.power p.space
  obtain ⟨o,ho,f⟩ := separate c hS (OpenCode U δ Z O (N.tick 0)) (openD p c (var c))
  refine ⟨o,ho,fun d => ?_⟩
  rw [f]
  refine ⟨fun h => ?_,fun ⟨hd,ss,t⟩ =>
    ⟨(g _ hd).mpr (PSet.subset_iff.mpr ss),(openIff p ss).mpr t⟩⟩
  have hv := c.down hS h.1
  have s : Normalize.sub d U := fun _ hp => PSet.subset_iff.mp ((g _ hv).mp h.1) hp
  exact ⟨hv,s,(openIff p s).mp h.2⟩

theorem ball (c : Frame V m) (top : Top p o) (ha : a ∈ U) (n k : ℕ) :
    ∃ b ∈ o, ∀ x, x ∈ b ↔ x ∈ U ∧ gap p a x < dyad n k := by
  have num (i) := c.down p.omega (N.mem i)
  obtain ⟨b,hb,u⟩ := separate c p.space (fun x => below δ Z a x (rad N n k))
    (belowD p.distance p.values (con c (c.down p.space ha)) (var c)
      (con c (c.pair (num n) (num k))))
  have r (x) := (u x).trans (and_congr_right fun hx => readsBelow p ha hx n k)
  refine ⟨b,(top.2 _).mpr ⟨hb,fun _ h => ((r _).mp h).1,?_⟩,r⟩
  intro x hx
  have e := ((r _).mp hx).2
  refine ⟨_,sub_pos.mpr e,fun y hy v => (r y).mpr ⟨hy,?_⟩⟩
  exact (gapTriangle p _ x _).trans_lt (by linarith)

theorem smallerBall (c : Frame V m) (top : Top p o) (ha : a ∈ U) {ε : ℝ} (pos : 0 < ε) :
    ∃ b ∈ o, a ∈ b ∧ ∀ x ∈ b, x ∈ U ∧ gap p a x < ε := by
  obtain ⟨n,k,_,z,h⟩ := dyadBetween le_rfl pos
  obtain ⟨b,hb,u⟩ := ball p c top ha n k
  exact ⟨_,hb,(u _).mpr ⟨ha,by rwa [selfGap]⟩,fun _ e => ⟨((u _).mp e).1,((u _).mp e).2.trans h⟩⟩

end IU1795.Ordinary.Fourth
end
