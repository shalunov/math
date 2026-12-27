import IU11122BinaryBorel

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ : V.obj} {A₀ B₀ C₀ D₀ M₀ N₀ : N V}

theorem binary_half (h : A₀ < B₀+B₀) :
    ∃ a, a < B₀ ∧ (A₀ = a+a ∨ A₀ = a+a+1) := by
  have pos : 0 < B₀ := by
    rcases (N.nonneg B₀).eq_or_lt with e|l
    · rw [← e,zero_add] at h
      exact (h.not_ge (N.nonneg _)).elim
    exact l
  obtain ⟨s,hs⟩ := V.cut B₀.val (V.env A₀.val) (fun z =>
    ∃ a, NatAdd V.toSets (z 0) (z 0) a ∧ V.sub a (z 1))
    (by apply D.some; apply D.both (codeNatAdd V 1 1 0);exact D.sub V 0 2)
  have test (a : N V) : V.mem a.val s ↔ a < B₀ ∧ a+a ≤ A₀ := by
    apply (hs _).trans
    apply and_congr N.lt.symm
    constructor
    · rintro ⟨_,e,k⟩
      obtain rfl := (add_iff (A := a) (B := a)).mp e
      exact k
    exact fun k => ⟨_,plus_spec a a,k⟩
  obtain ⟨i,mi,si,maxi⟩ := bounded_last V s B₀.num
    ⟨_,N.lt.mp pos,(test 0).mpr ⟨pos,by rw [zero_add];exact N.nonneg _⟩⟩
  let a : N V := ⟨i,V.omega_ord.1 _ B₀.num _ mi⟩
  obtain ⟨l,le⟩ := (test a).mp si
  refine ⟨a,l,?_⟩
  rcases le.eq_or_lt with e|lt
  · exact .inl e.symm
  refine .inr (le_antisymm (le_of_not_gt ?_) (step_le.mpr lt))
  intro k
  have bound : a+1+(a+1) ≤ A₀ := by
    rw [show a+1+(a+1) = a+a+1+1 by ring]
    exact step_le.mpr k
  have lt' : a+1 < B₀ := lt_of_not_ge fun g => h.not_ge ((add_le_add g g).trans bound)
  exact maxi _ (N.lt.mp lt') ((test _).mpr ⟨lt',bound⟩) (N.lt.mp (plus_incr a N.one_pos))

def RealizedPrefix (V : ZFCModel.{0}) (x d ω nul n : V.obj) :=
  ∀ w, V.atPair d n w → ∀ a, V.mem a w →
    ∃ u f, V.mem u x ∧ Path2 V ω nul nul u f ∧ V.atPair f n a

theorem dRealizedPrefix (V : ZFCModel.{0}) (x d ω nul n : Nat) :
    V.D (fun z => RealizedPrefix V (z x) (z d) (z ω) (z nul) (z n)) := by
  unfold RealizedPrefix
  repeat' first | apply dPath2 | apply D.atPair | apply D.both | apply D.some |
    apply D.imp | apply D.every | apply D.atom

theorem realized_iff (hd : Dyadic V d) (x : V.obj) (n : N V) :
    RealizedPrefix V x d V.omega V.empty n.val ↔
    ∀ a : N V, a < hd.width n → ∃ u f, V.mem u x ∧ ∃ hf : BinaryRun V u f, digitNum hf n = a := by
  constructor
  · intro h a l
    obtain ⟨u,f,mu,hf,ea⟩ := h _ (hd.map.2 _ n.num).2 _ (N.lt.mp l)
    exact ⟨u,f,mu,hf,N.ext (map_at hf.1 ea)⟩
  intro h w ew i mi
  rw [← map_at hd.map ew] at mi
  let a : N V := ⟨i,V.omega_ord.1 _ (hd.width n).num _ mi⟩
  obtain ⟨u,f,mu,hf,eq⟩ := h a (N.lt.mpr mi)
  have e : V.app f n.val = i := congrArg N.val eq
  exact ⟨u,f,mu,hf,e ▸ (hf.1.2 _ n.num).2⟩

variable (fair : FairProduct V.toSets V.one j x b μ)
include fair

theorem binary_every (hd : Dyadic V d) (i a : N V) (h : a < hd.width i) :
    ∃ u f, V.mem u x ∧ ∃ hf : BinaryRun V u f, digitNum hf i = a := by
  have ind := V.induct (push x (push d (push V.omega (V.env V.empty)))) (fun z =>
    RealizedPrefix V (z 1) (z 2) (z 3) (z 4) (z 0)) (dRealizedPrefix V 1 2 3 4 0)
  refine (realized_iff hd x i).mp (ind ?_ ?_ _ i.num) a h
  · apply (realized_iff hd x 0).mpr
    intro k lk
    rw [hd.start] at lk
    have eq : k = 0 := N.ext ((one_iff V.laws _).mp (N.lt.mp lk))
    obtain ⟨u,m,_⟩ := repeat_value j ((two_iff V.laws _).mpr (.inl rfl))
    obtain ⟨f,hf⟩ := binary_run V u
    exact ⟨u,f,(fair.2.1 u).mpr m,hf,(digit_start hf).trans eq.symm⟩
  intro n mn ih
  let m : N V := ⟨n,mn⟩
  change RealizedPrefix V x d V.omega V.empty (V.succ m.val)
  rw [← next_val m]
  apply (realized_iff hd x (m+1)).mpr
  intro k lk
  rw [hd.step] at lk
  obtain ⟨l,hl,or⟩ := binary_half lk
  obtain ⟨u,f,mu,hf,ef⟩ := (realized_iff hd x m).mp ih l hl
  have choose : ∃ yes : Bool, k = if yes then l+l+1 else l+l :=
    or.elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)
  obtain ⟨yes,ey⟩ := choose
  obtain ⟨v,mv,p,q⟩ := splice fair mu n yes
  obtain ⟨g,hg⟩ := binary_run V v
  refine ⟨v,g,mv,hg,?_⟩
  have s := ((prefix_iff hg hf m).mp p).trans ef
  have hit := q _ mn (not_self V _)
  rcases digit_step hg m with ⟨a',eq⟩|⟨a',eq⟩
  · rw [eq,s,ey,ite_eq_left (hit.mp a')]
  rw [eq,s,ey,ite_eq_right (mt hit.mpr a')]

end
end IU11122
