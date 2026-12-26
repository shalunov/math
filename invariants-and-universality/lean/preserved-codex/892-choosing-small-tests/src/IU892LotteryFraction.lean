import IU892HalfRetained
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

section
open IU823FO
variable {M : Model.{u}} {a b n q r : N M}

def need (q r : N M) := S (plus (times r q) (times r q))

theorem enough_hits (ma : times a (need q r) ≤ times n q) (lo : n ≤ plus b b)
    (b0 : 0 < b) : times a r < b := by
  refine (split_lt _ _).resolve_right fun ne => ?_
  have a0 : 0 < a := by
    rcases casesN a with rfl|⟨k,rfl⟩
    · rw [time_zero] at ne; exact (nlt ne b0).elim
    exact ltS.mpr (zle _)
  have le := ll ma (times_le q (ll lo (IU821FO.sum_mono ne ne)))
  rw [times_plus,times_assoc,← times_right] at le
  rw [times_comm a,times_comm a] at le
  exact nlt le (times_lt a0 (next _))
end

theorem lottery_fraction {n p q l r : N B} (pq : p < q) (n0 : 0 < n)
    (gt : Graph t n.v) (hF : PowerOf F T H) (all : CardAs l.v F) (ch : CardAs r.v H)
    (hf : MapTo f n.v F) (inj : InjectiveOn f) (size : l ≤ plus n n)
    (hg : MapTo g (need r q).v T) (gi : InjectiveOn g) (zh : z ∈ₘ H)
    (hit : ∀ i a j y b, Get f i a → Get g j y → Get a y z → Get t i b → x ∈ₘ b) :
    Above t x p.v q.v w := by
  obtain ⟨a,b,h,k,v,u,ha,hb,l⟩ := count_split Z hw gt x
  have sub : Sub b n.v := fun _ m => ((u _).mp m).1
  obtain ⟨f',m,o,e⟩ := submap Z hf inj sub
  refine ⟨a,h.v,n.v,gt,v,h.ok,ha,(rat_cmp Z hw p q h n).mpr (hit_count l
    (enough_hits (q:=r) ?_ size n0) pq)⟩
  apply miss_bound Z hw hF all ch m o hb hg gi zh
  intro i A j y r s d
  have ib := m.1.domain r
  obtain ⟨b',t'⟩ := gt.2.1 i (sub _ ib)
  exact ((u _).mp ib).2 ((v _).mpr ⟨b',t',hit _ _ _ _ _ (e _ _ r) s d t'⟩)

theorem read_list {A L h u : X} (r : ReadBank A L z t u U H c w)
    (a : ListAt A i k s) (b : ListAt L i k h) : ReadList s h z t u U H c w := by
  obtain ⟨e,g,l⟩ := a
  obtain ⟨f,q,y⟩ := b
  exact (r.2 _ _ _ g q).2 _ _ _ l y

#print axioms lottery_fraction
end IU892Transfer
