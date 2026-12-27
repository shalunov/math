import PermJoinNormal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
open IU16410 Classical
noncomputable section
universe u
namespace IU874.PermJoin
variable {M : Sets.{u}} (z : ZF M)
variable {C I J a b G H U K L δ F Q X Y P W R S Z E d f : M.obj}
variable {x y g h q r w o p t : M.obj}

open IU823FO
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ} {u v : Γ → B.obj}
variable {q' Z' s T V₀ : M.obj}

/-- The inner old-orbit value can be defined with one internal test on rows. -/
def Mode (M : Sets.{u}) (I J U δ L X P f s q : M.obj) :=
  Large M X P (fun x => Normal M I J U δ L x (M.app f (M.ordered s x)) q)

def ModeCode (M : Sets.{u}) (R I J U δ L X P f s q : M.obj) :=
  ∃ E, M.mem E P ∧ ∀ x, M.mem x X →
    (M.mem x E ↔ ∃ o, M.atPair f (M.ordered s x) o ∧ Chart M R I J U δ L x o q)

theorem dMode (R I J U δ L X P f : B.obj) (ds : V A u) (dq : V A v) :
    D A (fun a => ModeCode B.toSets R I J U δ L X P f (u a) (v a)) := by
  unfold ModeCode
  apply D.ex
  refine ((V.last _).mem (V.const P)).and ?_
  apply D.all
  refine ((V.last _).mem (V.const X)).imp (((V.last _).mem (V.last _).up).iff ?_)
  apply D.ex
  exact (atD (V.const f) (ds.up.up.up.ord (V.last _).up) (V.last _)).and
    (dChart R I J U δ L (V.last _).up (V.last _) dq.up.up.up)

include z
theorem mode_iff (cr : CodesRed M C R) (hd : M.Map δ U K)
    (hx : ∀ x, M.mem x X → tuple M C I x)
    (hy : Quotient M C J H Y) (ht : product M S X T) (hf : M.Map f T Y) (m : M.mem s S) :
    ModeCode M R I J U δ L X P f s q ↔ Mode M I J U δ L X P f s q := by
  apply exists_congr
  intro E
  apply and_congr_right
  intro _
  apply forall_congr'
  intro x
  apply forall_congr'
  intro n
  apply iff_congr Iff.rfl
  have v := hf.2 _ ((ht _).mpr ⟨s,x,m,n,rfl⟩)
  have e := chart_iff (q:=q) (L:=L) z cr hd (hx x n) hy v.1
  constructor
  · rintro ⟨o,g,k⟩
    rw [← z.app_eq hf g] at k
    exact e.mp k
  · exact fun t => ⟨_,v.2,e.mpr t⟩

theorem mode_graph (cr : CodesRed M C Z') (hj : KF M J)
    (hu : M.sub U I) (hk : M.sub K J)
    (hl : ∀ j, M.mem j L ↔ M.mem j J ∧ ¬ M.mem j K)
    (hd : M.Map δ U K) (sur : M.Onto δ U K)
    (ha : action M C J b H) (ind : Induced M H K L F)
    (hx : ∀ x, M.mem x X → tuple M C I x) (hp : uf M X P)
    (hy : Quotient M C J H Y) (hq : Quotient M C L F Q) (hr : uf M Q R)
    (ht : product M S X T) (hf : M.Map f T Y) :
    ∃ k, M.Map k S Q ∧ ∀ s, M.mem s S → ∀ q, M.mem q Q →
      Mode M I J U δ L X P f s q → M.app k s = q := by
  obtain ⟨e,w⟩ := member_of_uf z hr
  let B := Link.carrier z
  obtain ⟨k,hk',eq⟩ := default_graph z w (rel:=ModeCode M Z' I J U δ L X P f)
    (dMode Z' I J U δ L X P f (V.root B).up (V.last _)) S
  refine ⟨k,hk',?_⟩
  intro s m q n g
  have h (p) := mode_iff (P:=P) (q:=p) (L:=L) z cr hd hx hy ht hf m
  refine eq s m q n ((h q).mpr g) ?_
  intro q' n' k'
  obtain ⟨x,xm,u,v⟩ := z.large_point hp (ZF.large_and hp ((h q').mp k') g)
  exact normal_unique z hj hu hk hl sur ha ind hy (hf.2 _ ((ht _).mpr ⟨s,x,m,xm,rfl⟩)).1
    hq n' n u v

/-- Residual readout on one arbitrary internal event, before any placement
or support theorem. The old orbit is selected by the same graph for all tests. -/
theorem modal_event {k A : M.obj} (hv : uf M S V₀) (hp : uf M X P) (hk : M.Map k S Q)
    (hm : ∀ s, M.mem s S → ∀ q, M.mem q Q →
      Mode M I J U δ L X P f s q → M.app k s = q)
    (concentrated : Large M S V₀ (fun s => ∃ q, M.mem q Q ∧ Mode M I J U δ L X P f s q))
    (test : Large M S V₀ (fun s => Large M X P (fun x =>
      ∀ q, M.mem q Q → Normal M I J U δ L x (M.app f (M.ordered s x)) q → M.mem q A))) :
    Large M S V₀ (fun s => M.mem (M.app k s) A) := by
  obtain ⟨D,sub,r⟩ := z.preimage hk A
  obtain ⟨E,n,v⟩ := ZF.large_and hv concentrated test
  have ed : M.sub E D := by
    intro s m
    have ms := z.powerset_uf hv n _ m
    obtain ⟨⟨q,qn,w⟩,t⟩ := (v s ms).mp m
    obtain ⟨x,_,a',b'⟩ := z.large_point hp (ZF.large_and hp w t)
    apply (r _ ms).mpr
    rw [hm _ ms q qn w]
    exact b' q qn a'
  exact ⟨D,hv.2.2.2.1 _ _ ed sub n,r⟩

end IU874.PermJoin
