import Witness224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
open IU823FO.Machine
variable {x y W r₀ : Real M} {o g h p q : Fn M} {j : M.obj} {m n w i : N M}
variable {F P : M.obj} {l k : N M}

def Vote (W : Real M) (m : N M) (g : Fn M) (i v n : N M) (r : Real M) :=
  ¬ stage W 0 m r ∧ g (cp (Cyl r n) i) = S v

variable {v : N M}
theorem voteD (a : Inside g) (W : Real M) (m i v n : N M) :
    Region M (Vote W m g i v n) := fun r =>
  ((stageR W 0 m) r).neg.and (((FnV.fixed a).call ((cylD r (Num.const _)).cp
    (Num.const _))).eq (Num.const _))

theorem voteL (l : m ≤ n) (W : Real M) (g : Fn M) (i v : N M) :
    Local n (Vote W m g i v n) := by
  intro x y e h
  exact ⟨((stageL _ _ _).neg.upward l) x y e h.1,by rw [← cyl_eq e]; exact h.2⟩

theorem enough (a : Inside g) (L : Large W k) (s : ∀ r, ¬OpenAt W 0 r → Sim r g (bit x))
    (m i : N M) :
    ∃ n, m ≤ n ∧ pow n < stretch (size (Vote W m g i (bit x i) n) n) k := by
  let P := fun w => g (cp w i) = S (bit x i)
  have d : LocalPred M P := fun v =>
    ((FnV.fixed a).call (v.cp (Num.const _))).eq (Num.const _)
  obtain ⟨j,h⟩ := uniform_stable (W:=W) d (fun r e => (s r e i).st)
  let n := plus m j
  have t : j ≤ n := leQ _ _
  refine ⟨n,leP _ _,tll (closed_gt L n) (stretch_mono k (size_mono
    ((closedD W).region _) (voteD a _ _ _ _ _) n ?_))⟩
  intro r e
  exact ⟨(closedD W).2.1 _ _ (leP _ _) _ e,
    h r ((closedD W).2.1 _ _ t _ e) (Cyl r n) (by rw [Cyl,lo_tab]; exact t)
      ((agreeCyl (unword_cyl _)).mono t)⟩

theorem hits_closed {P : Real M → Prop} (d : Region M P) (loc : Local n P)
    (l : m ≤ n) (near : NearStage W 0 k m)
    (sub : ∀ x, P x → ¬stage W 0 m x)
    (big : pow n < stretch (size P n) k) :
    ∃ r, ¬OpenAt W 0 r ∧ P r := by
  have live (a : N M) : ∃ r, ¬stage W 0 (plus n a) r ∧ P r := by
    apply byContradiction
    intro bad
    have u := size_mono d (tailR W 0 m (plus n a)) (plus n a)
      (fun r h => ⟨not_not.mp fun e => bad ⟨r,e,h⟩,sub _ h⟩)
    have t := ll (stretch_mono k u) (near_tail near (ll l (leP _ _)))
    rw [size_scale d loc,stretch_swap,pow,stretch_assoc] at t
    exact nlt t (stretch_lt a big)
  let Q := fun j r => ¬stage W 0 j r ∧ (n ≤ j → P r)
  have dQ : ChoiceDef M Q := fun j r => ((closedD W).1 j r).and
    (((Num.const _).le j).imp (d r))
  have ant : AntitoneR Q := fun i j e r h =>
    ⟨(closedD W).2.1 i j e r h.1,fun a => h.2 (ll a e)⟩
  have low (i) : Local i (Q i) := fun r s e h =>
    ⟨(closedD W).2.2 i _ _ e h.1,fun a => loc r s (e.mono a) (h.2 a)⟩
  obtain ⟨r,c⟩ := nested dQ ant low fun i =>
    let ⟨x,e,p⟩ := live i
    ⟨x,(closedD W).2.1 _ _ (leQ _ _) x e,fun _ => p⟩
  exact ⟨r,fun h => let ⟨j,t⟩ := (covered _ _ _).mp h; (c j).1 t,(c n).2 (refl _)⟩

theorem vote_correct (a : Inside g) (s : ∀ r, ¬OpenAt W 0 r → Sim r g (bit x))
    (near : NearStage W 0 k m) (l : m ≤ n)
    (big : pow n < stretch (size (Vote W m g i v n) n) k) : v = bit x i := by
  obtain ⟨r,h,_,u⟩ := hits_closed (voteD a _ _ _ _ _) (voteL l _ _ _ _) l near
    (fun _ q => q.1) big
  exact injS (u.symm.trans (((s r h i).1 n).resolve_left (fun e => sn v (u.symm.trans e))))

end Joined224
