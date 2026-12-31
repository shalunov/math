import Inverse.ObstructionTable
import CohenInternal.Pull
import LeastPredecessor.Internal.Bridge
open LeastPredecessor.Internal
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100


/-- Scalar 8.9.3 failure at a specified upper name. The fresh theorem
rules this out only almost everywhere. -/
def bad (B G T : Real M) :=
  ∃ V W, TLe V T ∧ TLe W T ∧ MartinLof (join B V) W ∧
    TLe G (join (join B V) W) ∧ ¬TLe G (join B V)

theorem writes_total (a : ∀ k, ∃ t, writes e X t k Y) : Runs e X Y := by
  obtain ⟨Z,p⟩ := CohenInternal.runs_from_prefixes (e:=e) (x:=X) fun i => by
    obtain ⟨t,r⟩ := a (S i)
    exact ⟨t,Y,r⟩
  have q : bit Z = bit Y := by
    funext i
    obtain ⟨_,r⟩ := a (S i)
    exact r.unique p _ (next _)
  unfold LeastPredecessor.Internal.Runs at *
  rwa [←q]

theorem witness_words (p : Runs (lo i) T V) (q : Runs (lo (hi i)) T W)
    (s a : N M) :
    ∃ w, capture T i w ∧ span₀ w = s ∧ token w = a := by
  obtain ⟨t,b⟩ := p.prefix s
  obtain ⟨u,c⟩ := q.prefix s
  refine ⟨cp (plus t u) (cp s (cp (Cyl V s) (cp (Cyl W s) a))),?_⟩
  simp only [capture,span₀,tape₁,tape₂,token,lo_cp,hi_cp]
  exact ⟨⟨(b.grow (leP _ _)).change (sample_agrees _ _),
    (c.grow (leQ _ _)).change (sample_agrees _ _)⟩,trivial,trivial⟩

theorem checks_runs (u : ∀ j, ∃ w, affirmative B G T i j w) :
    ∃ V W, Runs (lo i) T V ∧ Runs (lo (hi i)) T W ∧
      Runs (lo (hi (hi i))) (join (join B V) W) G := by
  obtain ⟨V,p⟩ := CohenInternal.runs_from_prefixes (e:=lo i) (x:=T) fun j => by
    obtain ⟨w,r,l,_⟩ := u (S j)
    exact ⟨lo w,tape₁ w,fun k e => r.1 k (tll e l)⟩
  obtain ⟨W,q⟩ := CohenInternal.runs_from_prefixes (e:=lo (hi i)) (x:=T) fun j => by
    obtain ⟨w,r,l,_⟩ := u (S j)
    exact ⟨lo w,tape₂ w,fun k e => r.2 k (tll e l)⟩
  refine ⟨V,W,p,q,writes_total ?_⟩
  intro j
  obtain ⟨w,r,_,f⟩ := u j
  exact ⟨_,f.localize (flip (weave (weave (same _ _) (r.1.unique p)) (r.2.unique q)))⟩

theorem checks.bad (u : checks B G T i) : bad B G T := by
  obtain ⟨V,W,p,q,f⟩ := checks_runs u.1
  refine ⟨V,W,(programs _ _).mpr ⟨_,p⟩,(programs _ _).mpr ⟨_,q⟩,?_,
    (programs _ _).mpr ⟨_,f⟩,?_⟩
  · obtain ⟨_,_,_,_,_,_,v⟩ := Joint.universal (join B V)
    apply v (hi (hi (hi i)))
    intro e
    obtain ⟨a,l,m⟩ := joint_iff.mp e
    obtain ⟨w,b,c,d⟩ := witness_words p q (lo a) a
    obtain ⟨k,t⟩ := u.2 0
    apply (t w b).1
    unfold failsML
    rw [d]
    have h := (b.1.unique p).mono (.inl c.symm)
    exact ⟨.inl c.symm,(Joint.accept_local (weave (same _ _) h) _).mp l,
      m.transfer ((b.2.unique q).mono (.inl c.symm))⟩
  intro e
  obtain ⟨j,g⟩ := (programs _ _).mp e
  obtain ⟨k,t⟩ := u.2 j
  obtain ⟨s,a⟩ := g.prefix k
  obtain ⟨w,b,c,_⟩ := witness_words p q s 0
  apply (t w b).2
  exact (a.grow (.inl c.symm)).localize (weave (same _ _) (b.1.unique p))

end Inverse
