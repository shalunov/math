import IU885Joint
/-! All events read from a fixed prefix form a finite bank. This includes
every earlier output word regardless of the earlier block choices. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

variable {Q p W ρ A B J T S I R x y z m n U V : M}

def Prefix (m A : M) := (∀ x, x ∈ₘ A → Tape x) ∧
  ∀ x y, x ∈ₘ A → Tape y → Agree m x y → y ∈ₘ A

def Previous (m I : M) := ∀ A, A ∈ₘ I ↔ Prefix m A

theorem Prefix.sub (h : Prefix m A) : Sub A (power ωₘ) :=
  fun _ u => power_spec.mpr (h.1 _ u)

theorem Prefix.band (h : Prefix m A) : ∃ D, D ∈ₘ power (power m) ∧ Band m D A := by
  obtain ⟨D,d⟩ := separation (power m) (fun r => ∃ x, x ∈ₘ A ∧ Restricts x m r)
    (by iu884_formula)
  refine ⟨D,power_spec.mpr (fun _ u => ((d _).mp u).1),fun x => ?_⟩
  constructor
  · intro u
    have b := mem_cap x m
    exact ⟨h.1 _ u,cap x m,(d _).mpr ⟨power_spec.mpr (fun _ l => ((b _).mp l).2),
      x,u,b⟩,b⟩
  · rintro ⟨u,r,g,l⟩
    obtain ⟨_,y,v,w⟩ := (d _).mp g
    exact h.2 _ _ v u (fun i b => (and_iff_left b).symm.trans
      (((w i).symm.trans (l i)).trans (and_iff_left b)))

theorem prefix_band {D : M} (b : Band m D A) : Prefix m A := by
  refine ⟨fun _ u => ((b _).mp u).1,fun x y u v e => ?_⟩
  obtain ⟨_,r,g,l⟩ := (b x).mp u
  refine (b _).mpr ⟨v,r,g,fun i => (l i).trans ?_⟩
  exact ⟨fun ⟨a,t⟩ => ⟨(e i t).mp a,t⟩,fun ⟨a,t⟩ => ⟨(e i t).mpr a,t⟩⟩

theorem previous (m : M) : ∃ I, Previous m I := by
  obtain ⟨I,k⟩ := separation (power (power ωₘ)) (Prefix m) (by iu884_formula)
  exact ⟨I,fun A => (k _).trans (and_iff_right_of_imp (fun h => power_spec.mpr h.sub))⟩

theorem Previous.bank (h : RepresentativeLaw Q p W ρ) (k : m ∈ₘ ωₘ)
    (r : Previous m I) : Bank ρ I := by
  obtain ⟨F,g,l⟩ := graph_of (a:=power (power m)) (b:=power (power ωₘ)) (Band m)
    (by iu884_formula) (by
      intro D _
      obtain ⟨A,b⟩ := make_band m D
      exact ⟨A,power_spec.mpr b.sub,b⟩)
    (fun _ _ _ _ a b => ZF.ext fun i => (a i).trans (b i).symm)
  refine ⟨(k_nat _ k).power.power.image g ?_,?_⟩
  · intro A
    rw [r]
    constructor
    · intro q
      obtain ⟨D,e,u⟩ := q.band
      exact ⟨D,e,(l _ _).mpr ⟨e,u⟩⟩
    · rintro ⟨_,_,j⟩
      exact prefix_band ((l _ _).mp j).2
  intro A e
  obtain ⟨_,_,u⟩ := ((r _).mp e).band
  exact h.law.1.get (u.borel k)

def Rate (m H : M) := ∃ i j k, IsSucc m i ∧ IsSucc i j ∧
  IU845.Mul ωₘ (Transfer.half M).b.val i k ∧ IU845.Mul ωₘ k j H

theorem rate (a : Amount M) : Rate a.val (charge a).b.val :=
  ⟨_,_,_,a.is_next,a.next.is_next,mul_at.mpr rfl,mul_at.mpr rfl⟩

theorem Rate.unique (r : Rate m x) (t : Rate m y) : x = y := by
  obtain ⟨_,_,_,u,v,g,l⟩ := r
  obtain ⟨_,_,_,u',v',g',l'⟩ := t
  obtain rfl := (succ_eq u).trans (succ_eq u').symm
  obtain rfl := (succ_eq v).trans (succ_eq v').symm
  have Z := IU851.Join.host (model M)
  have w := IU851.Join.sameOmega (model M)
  obtain rfl := g.unique Z w g'
  exact l.unique Z w l'

