import B2DiracGraph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

theorem seenBefore.next (w : V.Map F V.omega (V.power Y)) (n : V.mem k V.omega) :
    seenBefore V F x (V.succ k) ↔ seenBefore V F x k ∨ V.mem x (V.app F k) := by
  constructor
  · rintro ⟨j,D,i,e,p⟩
    rcases (V.mem_succ _ _).mp i with i|rfl
    · exact .inl ⟨j,D,i,e,p⟩
    exact .inr ((map_at w e).symm ▸ p)
  rintro (⟨j,D,i,e,p⟩|p)
  · exact ⟨j,D,(V.mem_succ _ _).mpr (.inl i),e,p⟩
  exact ⟨_,_,end_mem _ _,(w.2 _ n).2,p⟩

theorem noMassBelow (V : ZFCModel.{0}) (v : V.obj) : ¬bitLess V V.omega v V.empty :=
  fun ⟨_,_,_,_,e⟩ => V.laws.empty_spec _ e

theorem diracMass.add (h : binaryInterval V X b) (l : diracMass V Y f K)
    (i : V.mem x Y) (w : V.Map F V.omega (V.power Y))
    (d : separatedSequence V F) (u : UnionOf V F U) : massSeries V X K x F U := by
  let y := V.app f x
  have sub (k) (m : V.mem k V.omega) := (V.laws.power_spec _ _).mp (w.2 _ m).1
  have all : V.sub U Y := by
    intro z r
    obtain ⟨_,n,a⟩ := (u _).mp r
    exact sub _ n _ a
  obtain ⟨p,v,e⟩ := firstHitGraph h F y
  refine ⟨p,v,(e _ V.laws.infinity.1.1).2 (fun ⟨_,_,a,_⟩ => V.laws.empty_spec _ a),?_,?_⟩
  · intro k n
    have next := e _ (V.laws.infinity.1.2 _ n)
    have eq := seenBefore.next (x := y) w n
    by_cases a : V.mem y (V.app F k)
    · have no : ¬seenBefore V F y k := by
        rintro ⟨j,D,jk,q,b⟩
        have t := d _ _ (V.omega_ord.1 _ n _ jk) n y ((map_at w q).symm ▸ b) a
        exact not_self (t ▸ jk)
      rw [(e _ n).2 no,(l _ _ i (sub _ n)).1 a,next.1 (eq.mpr (.inr a))]
      exact (massAdd.identities V _).2
    rw [(l _ _ i (sub _ n)).2 a]
    by_cases c : seenBefore V F y k
    · rw [(e _ n).1 c,next.1 (eq.mpr (.inl c))]
      exact (massAdd.identities V _).1
    rw [(e _ n).2 c,next.2 (fun q => c ((eq.mp q).resolve_right a))]
    exact (massAdd.identities V _).1
  intro z _
  constructor
  · intro r
    have my : V.mem y U := by
      by_contra n
      rw [(l _ _ i all).2 n] at r
      exact noMassBelow _ _ r
    obtain ⟨j,m,t⟩ := (u _).mp my
    have q := V.laws.infinity.1.2 _ m
    refine ⟨_,q,?_⟩
    rw [(e _ q).1 ((seenBefore.next w m).mpr (.inr t))]
    rw [(l _ _ i all).1 my] at r
    exact r
  rintro ⟨j,m,t⟩
  by_cases a : seenBefore V F y j
  · rw [(e _ m).1 a] at t
    obtain ⟨k,_,n,o,b⟩ := a
    have my := (u y).mpr ⟨k,V.omega_ord.1 _ m _ n,(map_at w o).symm ▸ b⟩
    rw [(l _ _ i all).1 my]
    exact t
  rw [(e _ m).2 a] at t
  exact (noMassBelow _ _ t).elim

end IU13B2.Dyadic.InternalTree.Loom
