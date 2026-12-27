import F223Collect
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
open IU225.PackedProgram IU225.FiniteCert
variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}
variable {T U : N M}

def Returns (B m Q : N M) (x : Real M) (T : N M) (y : Real M) (U n v : N M) :=
  ∃ w j, Chart B m Q v w ∧ Mark w j ∧ lo j = n ∧
    Holds x T (lo (hi j)) ∧ Holds y U (hi (hi j))

def ExactBit (B m Q : N M) (x : Real M) (T : N M) (y : Real M) (U n v : N M) :=
  ∀ b, Returns B m Q x T y U n b ↔ b = v

theorem first_bit (B m Q : N M) (x : Real M) (T : N M) (y : Real M) (U : N M) :
    ExactBit B m Q x T y U 0 (bx (lo T) (lo U)) := by
  intro v
  constructor
  · rintro ⟨w,j,a,b,l,g,h⟩
    have e := ((chart_at a b).resolve_right fun u => u.1 l).2
    rw [Lead,g.1,h.1] at e
    exact e.symm
  rintro rfl
  let j := node 0 (packet x T 0) (packet y U 0)
  obtain ⟨w,e,_,a,p⟩ := enlarge j 0 0
  have z : Chart B m Q (bx (lo T) (lo U)) 0 :=
    fun i hi => (lt0 i (by rwa [lo_zero] at hi)).elim
  have g : RuleAt B m Q (bx (lo T) (lo U)) w j :=
    .inl (by simp only [Lead,j,node,packet,lo_cp,hi_cp,and_self])
  refine ⟨w,j,extend_chart z e p g,a,lo_cp _ _,?_⟩
  simp only [j,node,hi_cp,lo_cp]
  exact ⟨packet_holds _ _ _,packet_holds _ _ _⟩

def Voter (B m Q : N M) (x : Real M) (T : N M) (y : Real M) (U n v a : N M) :=
  ∃ r t s u, StepAt B a x T r t ∧ StepAt B a y U s u ∧ ExactBit B m Q r t s u n v

theorem can_vote (v : Voter B m Q x T y U n v₀ a₀) :
    ∃ w k, Chart B m Q v₀ w ∧ Can B n x T y U a₀ w k := by
  obtain ⟨r,t,s,u,f,g,d⟩ := v
  obtain ⟨w,j,a,b,l,p,q⟩ := (d _).mpr rfl
  obtain ⟨k,h⟩ := link_complete f p
  obtain ⟨i,e⟩ := link_complete g q
  exact ⟨w,plus k i,a,j,b,l,fun _ _ z t =>
    ⟨h _ _ (ll (leP _ _) z) (ll (leP _ _) t),e _ _ (ll (leQ _ _) z) (ll (leQ _ _) t)⟩⟩

theorem votes_suffice (l : c < lo Q) (d : ∀ a, a < m → Seat Q c a →
    Voter B m Q x T y U n v₀ a) :
    Returns B m Q x T y U (S n) v₀ := by
  obtain ⟨w,k,z,f⟩ := collect (fun a ha g => can_vote (d a ha g))
  let j := node (S n) (packet x T k) (packet y U k)
  obtain ⟨v,e,h,p,t⟩ := enlarge j k w
  have r : RuleAt B m Q v₀ v j := by
    refine .inr ⟨by rw [show lo j = S n from lo_cp _ _]; exact sn _,c,l,fun a ha b => ?_⟩
    obtain ⟨i,g,m',s⟩ := f a ha b
    have u := e.2 _ g
    refine ⟨i,u.1,u,?_,?_⟩
    · rw [m']; exact (lo_cp _ _).symm
    simp only [j,node,hi_cp,lo_cp]
    exact s _ _ h (refl _)
  refine ⟨v,j,extend_chart z e t r,p,lo_cp _ _,?_⟩
  simp only [j,node,hi_cp,lo_cp]
  exact ⟨packet_holds _ _ _,packet_holds _ _ _⟩

/-- Even a malicious table for all remaining children cannot produce a
second answer. This argument never asks whether a partial query diverges. -/
theorem vote_step (cross : Cross m Q) (l : c < lo Q) (d : ∀ a, a < m → Seat Q c a →
    Voter B m Q x T y U n v₀ a) :
    ExactBit B m Q x T y U (S n) v₀ := by
  intro b
  refine ⟨?_,fun z => z.symm ▸ votes_suffice l d⟩
  rintro ⟨w,j,r,g,z,p,q⟩
  obtain ⟨_,i,h,u⟩ := (chart_at r g).resolve_left (fun e => sn n (z.symm.trans e.1))
  obtain ⟨a,ha,hc,hi'⟩ := cross c l i h
  obtain ⟨x',T',y',U',tx,ty,e⟩ := d a ha hc
  obtain ⟨k,_,m',s',px,py⟩ := u a ha hi'
  exact (e _).mp ⟨w,k,r,m',injS (s'.trans z),link_sound tx p px,link_sound ty q py⟩

end IU223FO.Fixed
