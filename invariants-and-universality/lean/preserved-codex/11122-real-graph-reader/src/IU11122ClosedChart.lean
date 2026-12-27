import IU11122Survivors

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

theorem survivor_exists (ch : CantorChart V d I F) (su : V.sub U (V.power V.omega))
    (cy : Normalized V y) (cl : ClosePrefix V U F y V.empty V.empty) :
    ∀ n, V.mem n V.omega → ∃ b, V.sub b V.omega ∧ ClosePrefix V U F y b n := by
  have ih := V.induct (push U (push F (push y (V.env V.omega)))) (fun z =>
    ∃ b, V.sub b (z 4) ∧ ClosePrefix V (z 1) (z 2) (z 3) b (z 0))
    (D.some ((D.sub V 0 5).both (dClosePrefix V 2 3 4 0 1)))
  apply ih
  · exact ⟨V.empty,fun _ h => (V.laws.empty_spec _ h).elim,cl⟩
  rintro n mn ⟨b,_,cb⟩
  exact close_step ch su cy mn cb

theorem survivor_unique (ch : CantorChart V d I F) (su : V.sub U (V.power V.omega))
    (cy : Normalized V y) :
    ∀ n, V.mem n V.omega → ∀ b c, V.sub b V.omega → V.sub c V.omega →
      ClosePrefix V U F y b n → ClosePrefix V U F y c n → SameBits V b c n := by
  have ih := V.induct (push U (push F (push y (V.env V.omega)))) (fun z =>
    ∀ b c, V.sub b (z 4) → V.sub c (z 4) →
      ClosePrefix V (z 1) (z 2) (z 3) b (z 0) → ClosePrefix V (z 1) (z 2) (z 3) c (z 0) →
      SameBits V b c (z 0)) (by
        unfold SameBits
        repeat' first | apply dClosePrefix | apply D.sub | apply D.atom | apply D.iff |
          apply D.imp | apply D.every)
  apply ih
  · exact fun _ _ _ _ _ _ _ h => (V.laws.empty_spec _ h).elim
  intro n mn prev b c sb sc cb cc
  have sub : V.sub n (V.succ n) := fun _ m => (V.mem_succ _ _).mpr (.inl m)
  have eq := prev b c sb sc (close_mono cb sub) (close_mono cc sub)
  apply (same_bits_succ V b c n).mpr
  exact ⟨eq,fun m => Classical.byContradiction fun h =>
    separate_children ch su cy ⟨n,mn⟩ sc sb cc cb (fun k mk => (eq k mk).symm) h m,
    fun m => Classical.byContradiction fun h =>
      separate_children ch su cy ⟨n,mn⟩ sb sc cb cc eq h m⟩

theorem survivor_branch (ch : CantorChart V d I F) (su : V.sub U (V.power V.omega))
    (cy : Normalized V y) (cl : ClosePrefix V U F y V.empty V.empty) :
    ∃ b, V.sub b V.omega ∧ ∀ n, V.mem n V.omega → ClosePrefix V U F y b n := by
  obtain ⟨b,hb⟩ := V.cut V.omega (push U (push F (push y (V.env V.omega)))) (fun z =>
    ∃ c m, V.sub c (z 4) ∧ m = V.succ (z 0) ∧ ClosePrefix V (z 1) (z 2) (z 3) c m ∧ V.mem (z 0) c)
    (by repeat' first | apply dClosePrefix | apply D.sub | apply D.succEq | apply D.atom | apply D.both | apply D.some)
  refine ⟨b,fun i m => ((hb i).mp m).1,?_⟩
  intro n mn
  obtain ⟨c,sc,cc⟩ := survivor_exists ch su cy cl n mn
  have eq : SameBits V b c n := by
    intro i mi
    have m := V.omega_ord.1 _ mn _ mi
    have sub : V.sub (V.succ i) n := fun k h =>
      ((V.mem_succ _ _).mp h).elim (fun t => (num_card V mn).1.1 _ mi _ t) (fun e => e.symm ▸ mi)
    have ci := close_mono cc sub
    constructor
    · intro h
      obtain ⟨_,a,_,sa,rfl,ca,ma⟩ := (hb i).mp h
      exact (survivor_unique ch su cy _ (V.laws.infinity.1.2 i m) a c sa sc ca ci i
        ((V.mem_succ _ _).mpr (.inr rfl))).mp ma
    exact fun h => (hb _).mpr ⟨m,c,_,sc,rfl,ci,h⟩
  intro p q mp hq
  obtain ⟨v,w,mu,cv,k⟩ := cc p q mp hq
  exact ⟨v,w,mu,fun i mi => (eq _ mi).trans (cv _ mi),k⟩

def PrefixClosed (V : ZFCModel.{0}) (U : V.obj) :=
  V.sub U (V.power V.omega) ∧ ∀ b, V.sub b V.omega →
    (∀ n, V.mem n V.omega → ∃ c, V.mem c U ∧ SameBits V b c n) → V.mem b U

theorem chart_closed (ch : CantorChart V d I F) (closed : PrefixClosed V U)
    (cy : Normalized V y) :
    ClosePrefix V U F y V.empty V.empty ↔ ∃ b, V.mem b U ∧ V.app F b = y := by
  constructor
  · intro cl
    obtain ⟨b,sb,surv⟩ := survivor_branch ch closed.1 cy cl
    have cb := chart_normal ch sb
    refine ⟨b,closed.2 _ sb ?_,V.laws.ext _ _ (fun q => ?_)⟩
    · intro n mn
      obtain ⟨p,q,mp,hq⟩ := filled cy
      obtain ⟨c,_,mc,eq,_⟩ := surv _ mn p q mp hq
      exact ⟨c,mc,eq⟩
    constructor
    · intro m
      by_contra nq
      obtain ⟨pq,r,mr,l⟩ := cb.1.2.1 q m
      obtain ⟨n,mn,h⟩ := chart_open_ray ch sb mr
      exact upper_closure ch closed.1 cy (surv n mn) h ⟨(normal_mem cb mr).1,q,pq,nq,l⟩
    intro m
    by_contra nq
    obtain ⟨pq,r,mr,l⟩ := cy.1.2.1 q m
    obtain ⟨n,mn,h⟩ := chart_mesh ch sb (q := r) ⟨(normal_mem cy mr).1,q,pq,nq,l⟩
    exact lower_closure ch closed.1 cy (surv n mn) h mr
  rintro ⟨b,mb,rfl⟩ p q mp hq
  exact ⟨b,_,mb,fun _ m => (V.laws.empty_spec _ m).elim,(ch.2.2.1.2 _ (closed.1 _ mb)).2,
    mp,upper_out cy.1 hq⟩

end
end IU11122
