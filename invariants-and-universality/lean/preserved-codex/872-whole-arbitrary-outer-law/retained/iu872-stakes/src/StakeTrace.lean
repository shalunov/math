import StakeBranch

/-! The least stake at a given bit fixes the offer uniquely because
the two stakes have prescribed sum. A branch of the pruned tree thus
determines the entire pair of plays even for a second-player strategy. -/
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
variable {T R A C x y n m u v t w z p q s l r : V} {b' : Bool}

variable (str : h.StakeStrategy T R b') (tab : h.IsLedger R A)
include str tab

theorem st_unique_step {l' r' : V} (N : Bud M A x y (M.succ n) l r)
    (P : Bud M A u v (M.succ n) l' r') (hn : M.E n M.N)
    (sx : M.Same n x u) (sy : M.Same (M.succ n) y v) : M.Same (M.succ n) x u := by
  have sub : M.Sub n (M.succ n) := fun _ e => h.succ.mpr (.inl e)
  have sy' := same_cut sy sub
  obtain ⟨a,d,node,_,_⟩ := h.st_prefix str tab N hn sub
  obtain ⟨hx,hy⟩ := str.typed _ _ ((tab _ _ _ _ _).mp N.1).1
  obtain ⟨hu,_⟩ := str.typed _ _ ((tab _ _ _ _ _).mp P.1).1
  obtain ⟨z,_,yz,_⟩ := (h.space_iff.mp hy).2 _ hn
  have vz := (sy _ h.ord_next _).mp yz
  have lr := N.2 _ h.ord_next _ _ _ yz N.1 _ ⟨u,v,_,P.1,sx,sy',vz⟩
  have rl := P.2 _ h.ord_next _ _ _ vz P.1 _ ⟨x,y,_,N.1,same_flip sx,same_flip sy',yz⟩
  obtain rfl : l = l' := h.ext fun t => ⟨lr t,rl t⟩
  have refl (t : V) : M.Same n t t := fun _ _ _ => Iff.rfl
  obtain ⟨i,j,_,_,add,xw,_,_,jj⟩ := h.st_child str tab node.1 N.1 (refl _) (refl _) yz
  obtain ⟨i',j',_,_,add',uw,_,_,kk⟩ := h.st_child str tab node.1 P.1 sx sy' vz
  have eq := add.trans add'.symm
  have id : i = i' ∧ j = j' := by
    rcases jj with ⟨e,a⟩|⟨e,a⟩ <;> rcases kk with ⟨f,b⟩|⟨f,b⟩
    · obtain rfl : i = i' := Subtype.ext (a.symm.trans b)
      exact ⟨rfl,h.st_cancel eq⟩
    · exact (h.succ_ne_zero (f.symm.trans e)).elim
    · exact (h.succ_ne_zero (e.symm.trans f)).elim
    · obtain rfl : j = j' := Subtype.ext (a.symm.trans b)
      rw [h.st_comm i j,h.st_comm i' j] at eq
      exact ⟨h.st_cancel eq,rfl⟩
  obtain ⟨rfl,rfl⟩ := id
  exact h.st_same_step (h.space_iff.mp hx) (h.space_iff.mp hu) sx xw uw

theorem st_unique {l' r' : V} (N : Bud M A x y n l r)
    (P : Bud M A u v n l' r') (sy : M.Same n y v) : M.Same n x u := by
  have hn := ((tab _ _ _ _ _).mp N.1).2.1
  refine h.nat_ind (fun i => M.Sub i n → M.Same i x u)
    (by unfold Same Sub; zf_form) (fun _ _ e => (h.empty e).elim) ?_ hn (fun _ e => e)
  intro i hi ih sub
  have hs := h.ind.2 _ hi
  obtain ⟨_,_,c,_,_⟩ := h.st_prefix str tab N hs sub
  obtain ⟨_,_,d,_,_⟩ := h.st_prefix str tab P hs sub
  exact h.st_unique_step str tab c d hi (ih (fun _ e => sub _ (h.succ.mpr (.inl e)))) (same_cut sy sub)

omit tab in
theorem st_closed (hx : M.E x h.reals) (hy : M.E y h.reals)
    (late : ∀ n, M.E n M.N → ∃ u v, M.App R u v ∧ M.Same n x u ∧ M.Same n y v) :
    M.App R x y := by
  cases b'
  · obtain ⟨t,win⟩ := str.first rfl _ hy
    have eq : x = t := by
      apply h.fun_ext (h.space_iff.mp hx) (h.space_iff.mp (str.typed _ _ win).1)
      intro i hi w xw
      obtain ⟨u,v,p,sx,sy⟩ := late _ (h.ind.2 _ hi)
      have same := str.one rfl _ _ _ _ _ p win (h.ind.2 _ hi) (same_flip sy)
      exact (same _ (h.succ.mpr (.inl h.ord_next)) _).mp ((sx _ h.ord_next _).mp xw)
    exact eq.symm ▸ win
  · obtain ⟨t,win⟩ := str.last rfl _ hx
    have eq : y = t := by
      apply h.fun_ext (h.space_iff.mp hy) (h.space_iff.mp (str.typed _ _ win).2)
      intro i hi w yw
      obtain ⟨u,v,p,sx,sy⟩ := late _ (h.ind.2 _ hi)
      have same := str.two rfl _ _ _ _ _ p win hi (same_flip sx)
      exact (same _ h.ord_next _).mp ((sy _ h.ord_next _).mp yw)
    exact eq.symm ▸ win

def StShadow (M : Ops V) (A n t : V) :=
  ∃ x y p q, Bud M A x y n p q ∧ M.Same n t y

theorem st_assemble (all : ∀ n, M.E n M.N → StShadow M A n t) :
    ∃ x, M.E x h.reals ∧ ∀ n, M.E n M.N →
      ∀ u v p q, Bud M A u v n p q → M.Same n t v → M.Same n x u := by
  let Q := fun i w => ∃ u v p q, Bud M A u v (M.succ i) p q ∧
    M.Same (M.succ i) t v ∧ M.App u i w
  have tot (i) (hi : M.E i M.N) : ∃ w, M.E w M.N ∧ Q i w ∧
      ∀ z, M.E z M.N → Q i z → z = w := by
    obtain ⟨u,v,p,q,bud,tv⟩ := all _ (h.ind.2 _ hi)
    have hu := (str.typed _ _ ((tab _ _ _ _ _).mp bud.1).1).1
    obtain ⟨w,hw,uw,_⟩ := (h.space_iff.mp hu).2 _ hi
    refine ⟨w,hw,⟨u,v,p,q,bud,tv,uw⟩,?_⟩
    rintro z _ ⟨_,_,_,_,b,tv',uz⟩
    have eq := h.st_unique str tab b bud (same_join (same_flip tv') tv)
    exact h.app_unique (h.space_iff.mp hu) ((eq _ h.ord_next _).mp uz) uw
  obtain ⟨x,fx,ex⟩ := h.function M.N M.N Q (by unfold Q Bud Trim Quotes Ledger Same Sub; zf_form) tot
  refine ⟨x,h.space_iff.mpr fx,?_⟩
  intro n hn u v p q bud tv i hi w
  have h' := (h.nat_props hn).1 _ hi
  have sub := h.restrict_succ hn hi
  obtain ⟨a,d,b,_,_⟩ := h.st_prefix str tab bud (h.ind.2 _ h') sub
  have hu := (str.typed _ _ ((tab _ _ _ _ _).mp b.1).1).1
  obtain ⟨z,hz,uz,_⟩ := (h.space_iff.mp hu).2 _ h'
  have xz := (ex _ _).mpr ⟨h',hz,u,v,_,_,b,same_cut tv sub,uz⟩
  exact ⟨fun f => h.app_unique fx xz f ▸ uz,fun f => h.app_unique (h.space_iff.mp hu) uz f ▸ xz⟩

end
end IU872.ZF.Ops.Model

