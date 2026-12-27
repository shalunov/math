import StakeGame

/-! The actual strategy graph is used on full opponent streams. Its
answers agree on the appropriate initial segments. No family of plays
is supplied from outside the model. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section
local infixl:65 " ⊞ " => h.stakeAdd
local infix:50 " ≼ " => stakeLe
local infix:50 " ≺ " => stakeLt
local notation "Z" => h.bz
local notation "S" => h.bs
variable {a b c d i j k : BN M}
local notation "D₂" => h.stDouble
local notation "D₄" => h.stFour

variable {T R x y n u v t w z : V} {b' : Bool}

structure StakeStrategy (T R : V) (second : Bool) : Prop where
  typed : ∀ x y, M.App R x y → M.E x h.reals ∧ M.E y h.reals
  first : second = false → ∀ y, M.E y h.reals → ∃ x, M.App R x y
  last : second = true → ∀ x, M.E x h.reals → ∃ y, M.App R x y
  one : second = false → ∀ x y u v n, M.App R x y → M.App R u v → M.E n M.N →
    M.Same n y v → M.Same (M.succ n) x u
  two : second = true → ∀ x y u v n, M.App R x y → M.App R u v → M.E n M.N →
    M.Same (M.succ n) x u → M.Same (M.succ n) y v
  won : ∀ x y, M.App R x y → (if second then ¬ h.StakeWin T x y else h.StakeWin T x y)

theorem stake_strategy (ad : h.AD) (T : V) : ∃ R b, h.StakeStrategy T R b := by
  obtain ⟨W,sw,ew⟩ := h.st_payoff T
  rcases ad W sw with ⟨s,hs,win⟩|⟨s,hs,win⟩
  · obtain ⟨R,_,e⟩ := h.graph h.reals h.reals (fun x y => M.Follows false s y x)
      (FO.follows false .c .last (.prev .root))
    refine ⟨R,false,fun _ _ p => ⟨((e _ _).mp p).1,((e _ _).mp p).2.1⟩,
      ?_,by simp,?_,by simp,?_⟩
    · intro _ y hy
      obtain ⟨x,hx,r,_⟩ := h.response hs hy
      exact ⟨x,(e _ _).mpr ⟨hx,hy,r⟩⟩
    · intro _ x y u v n p q hn same
      obtain ⟨hx,_,f⟩ := (e _ _).mp p
      obtain ⟨hu,hv,g⟩ := (e _ _).mp q
      exact h.strategy_same hs hv hx hu f g hn same
    · intro x y p
      obtain ⟨hx,hy,f⟩ := (e _ _).mp p
      exact (ew x y hx hy).mp (win _ hx _ hy f)
  · obtain ⟨R,_,e⟩ := h.graph h.reals h.reals (fun x y => M.Follows true s x y)
      (FO.follows true .c (.prev .root) .last)
    refine ⟨R,true,fun _ _ p => ⟨((e _ _).mp p).1,((e _ _).mp p).2.1⟩,
      by simp,?_,by simp,?_,?_⟩
    · intro _ x hx
      obtain ⟨y,hy,r,_⟩ := h.response hs hx
      exact ⟨y,(e _ _).mpr ⟨hx,hy,r⟩⟩
    · intro _ x y u v n p q hn same
      obtain ⟨_,hy,f⟩ := (e _ _).mp p
      obtain ⟨hu,hv,g⟩ := (e _ _).mp q
      exact h.strategy_same hs hu hy hv f g (h.ind.2 n hn) same
    · intro x y p
      obtain ⟨hx,hy,f⟩ := (e _ _).mp p
      exact fun k => win _ hx _ hy f ((ew x y hx hy).mpr k)

theorem st_play_succ (p : h.Played x y n)
    (o : h.Offered x y n) (g : h.Accepted x y n) : h.Played x y (M.succ n) :=
  fun _ hk => (h.succ.mp hk).elim (p _) (fun e => e.symm ▸ And.intro o g)

theorem st_forced (str : h.StakeStrategy T R false) (path : M.App R x y)
    (hn : M.E n M.N) (played : h.Played x y n) : h.Offered x y n := by
  have win : h.StakeWin T x y := str.won _ _ path
  rcases win with ⟨p,_⟩|⟨k,hk,p,o,bad⟩
  · exact (p _ hn).1
  rcases h.compare_nat hn hk with e|e
  · exact (p _ e).1
  rcases h.succ.mp e with e|rfl
  · exact (bad (played _ e).2).elim
  · exact o

theorem st_answer (str : h.StakeStrategy T R true) (path : M.App R x y)
    (hn : M.E n M.N) (played : h.Played x y n) (o : h.Offered x y n) :
    h.Accepted x y n := by
  have win : ¬ h.StakeWin T x y := str.won _ _ path
  exact Classical.byContradiction fun bad => win (.inr ⟨n,hn,played,o,bad⟩)

include h in
theorem st_same_step (fx : M.IsFun x M.N M.N) (fy : M.IsFun y M.N M.N)
    (s : M.Same n x y) (xz : M.App x n z) (yz : M.App y n z) :
    M.Same (M.succ n) x y := by
  intro i hi j
  rcases h.succ.mp hi with hi|rfl
  · exact s i hi j
  · exact ⟨fun e => h.app_unique fx xz e ▸ yz,fun e => h.app_unique fy yz e ▸ xz⟩

theorem st_continue (str : h.StakeStrategy T R true) (path : M.App R x y)
    (hn : M.E n M.N) (hw : M.E w M.N) :
    ∃ u v, M.App R u v ∧ M.Same n x u ∧ M.Same n y v ∧ M.App u n w := by
  obtain ⟨u,hu,uw,sx⟩ := h.patch_stream (str.typed _ _ path).1 hn hw
  obtain ⟨v,p⟩ := str.last rfl _ hu
  refine ⟨u,v,p,sx,?_,uw⟩
  rcases h.predecessor hn with rfl|⟨k,hk,rfl⟩
  · exact fun _ e => (h.empty e).elim
  · exact str.two rfl _ _ _ _ _ path p hk sx

theorem st_live (str : h.StakeStrategy T R b') (path : M.App R x y)
    (hn : M.E n M.N) (p : h.Played x y n) :
    ∃ a d : BN M, h.StakeAt x y n a.val d.val ∧ Z ≺ a ∧ a ≼ d := by
  rcases h.predecessor hn with rfl|⟨k,hk,rfl⟩
  · exact ⟨S (S Z),S (S (S (S Z))),h.st_at_zero x y,
      h.succ.mpr (.inl h.ord_next),fun _ e => h.succ.mpr (.inl (h.succ.mpr (.inl e)))⟩
  obtain ⟨⟨a,d,w,_,xw,_,_,_,_,_,_,_,_,_,f,g,li,lj,_⟩,u,v,at'⟩ := p _ h.ord_next
  obtain ⟨hx,hy⟩ := str.typed _ _ path
  obtain ⟨z,_,yz,_⟩ := (h.space_iff.mp hy).2 _ hk
  obtain ⟨_,_,_,fw,gw,pos,alt⟩ := (h.st_at_next hx hy hk xw yz).mp at'
  obtain ⟨rfl,rfl⟩ := h.enc_inj f fw
  obtain ⟨rfl,rfl⟩ := h.enc_inj g gw
  obtain ⟨hl,hr,_⟩ := (h.pairTable_spec _ _ _).mp g
  have hd := ((h.pairTable_spec _ _ _).mp f).1
  rcases alt with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact ⟨⟨_,hl⟩,⟨_,hd⟩,at',pos,li⟩
  · exact ⟨⟨_,hr⟩,⟨_,hd⟩,at',pos,lj⟩

end
end IU872.ZF.Ops.Model

