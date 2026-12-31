import CohenAssembly.Section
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

theorem oracle_ext (e : N M) (B : Real M) (k : N M) (a : Agree V A t) :
    trial e V B k t = trial e A B k t := by
  funext z
  exact propext ⟨fun q => writes.localize q (weave a (same z _)),
    fun q => writes.localize q (weave (flip a) (same z _))⟩

theorem step_change (e d : N M) (B Y : Real M) (l k j : N M)
    (a : Agree V A (plus t h)) :
    smallStep e d V B Y l k j t h ↔ smallStep e d A B Y l k j t h := by
  unfold smallStep both
  rw [oracle_ext e B k (a.mono (leP _ _)),oracle_ext d Y j (a.mono (leP _ _)),
    oracle_ext e B k (a.mono (leQ _ _))]

def chart (e d a : N M) (B G : Real M) (l w m r h : N M) (z : Real M) :=
  plus m (lo r) ≤ h ∧ ∃ p, p < h ∧ S r ≤ lo (lo p) ∧ plus (hi r) (hi p) ≤ lo (lo p) ∧
    writes a (input B G z) h (lo (lo p)) (sample (lo p)) ∧
    smallStep e d (sample (lo p)) B (sample w) l (plus m (lo r)) (lo w) (hi r) (hi p)

theorem chart_change (b : Agree B A h) (c : Agree G y h) (a : Agree r s h)
    (g : chart e d a₀ B G l w m i h r) :
    chart e d a₀ A y l w m i h s := by
  obtain ⟨u,p,hp,t,k,v,q⟩ := g
  exact ⟨u,p,hp,t,k,v.localize (weave (weave b c) a),
    (smallStep_ext _ _ _ _ _ _ _ _ (b.mono u)).mp q⟩

theorem chart_grow (g : chart e d a₀ B G l w m i h r) (a : h ≤ t) :
    chart e d a₀ B G l w m i t r := by
  obtain ⟨u,p,hp,s,k,v,q⟩ := g
  exact ⟨ll u a,p,tll hp a,s,k,v.grow a,q⟩

theorem chartPC {X Y Z : N M → Real M} (e d a : N M) (b : Digits A X) (c : Digits A Y)
    (l : Computes (bit A) α) (w : Computes (bit A) β) (m : Computes (bit A) γ)
    (i : Computes (bit A) δ) (h : Computes (bit A) ε) (z : Digits A Z) :
    Check (bit A) (fun p => chart e d a (X p) (Y p) (α p) (β p) (γ p) (δ p) (ε p) (Z p)) := by
  have k := m.add i.left
  have v := (b.weave c).weave z
  unfold chart
  apply Check.both (Check.le k h)
  apply checkSome _ h
  exact (Check.le (i.succ.ap ident.left) ident.right.left.left).both
    ((Check.le ((i.right.ap ident.left).add ident.right.right) ident.right.left.left).both
      ((writesPC a (v.pre ident.left) (h.ap ident.left) ident.right.left.left
        (Digits.word ident.right.left)).both
      (smallStepPC e d (Digits.word ident.right.left) (b.pre ident.left)
        (Digits.word (w.ap ident.left)) (l.ap ident.left) (k.ap ident.left)
        (w.left.ap ident.left) (i.right.ap ident.left) ident.right.right)))

theorem chart_stages (e d a : N M) (B G : Real M) (l w m : N M) :
    Stages (join B G) (chart e d a B G l w m) :=
  ⟨fun _ _ _ _ r q => chart_change (same _ _) (same _ _) r q,
    fun _ _ _ h _ q => chart_grow q h,chartPC _ _ _ (Digits.fixed (join_l _ _))
      (Digits.fixed (join_r _ _)) (kon _) (kon _) (kon _) ident.left ident.right.left
      (Digits.word ident.right.right)⟩

def returns (e d a : N M) (B G : Real M) (l w m : N M) (z : Real M) :=
  ∃ V, Runs a (input B G z) V ∧ tailSmall e d V B (sample w) l (lo w) m

theorem chart_iff (e d a : N M) (B G : Real M) (l w m : N M) (x : Real M) :
    everyRow (chart e d a B G l w m) x ↔ returns e d a B G l w m x := by
  constructor
  · intro r
    obtain ⟨V,u⟩ : ∃ V, Runs a (input B G x) V := by
      apply runs_from_prefixes
      intro i
      obtain ⟨h,_,p,_,v,_,q,_⟩ := r i
      exact ⟨_,_,fun j b => q j (tll b v)⟩
    refine ⟨V,u,(tailSmall_iff _ _ _ _ _ _ _ _).mpr ?_⟩
    intro i
    obtain ⟨h,_,p,_,_,v,q,g⟩ := r i
    exact ⟨hi p,(step_change _ _ _ _ _ _ _ ((writes.unique q u).mono v)).mpr g⟩
  rintro ⟨V,u,h⟩ i
  obtain ⟨q,r⟩ := (tailSmall_iff _ _ _ _ _ _ _ _).mp h i
  let k := plus (S i) (plus (hi i) q)
  obtain ⟨t,f⟩ := Runs.prefix u k
  let p := cp (Cyl V k) q
  have g := sample_agrees V k
  refine ⟨plus (plus m (lo i)) (plus (S p) t),leP _ _,p,
    tll (next _) (ll (leP _ _) (leQ _ _)),?_⟩
  simp only [p,lo_cp,hi_cp,show lo (Cyl V k) = k from lo_tab _ _]
  exact ⟨leP _ _,leQ _ _,(f.change g).grow (ll (leQ _ _) (leQ _ _)),
    (step_change _ _ _ _ _ _ _ (g.mono (leQ _ _))).mp r⟩

end CohenAssembly
