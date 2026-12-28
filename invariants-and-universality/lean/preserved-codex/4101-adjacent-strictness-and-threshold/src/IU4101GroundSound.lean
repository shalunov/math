import IU4101GroundNames
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101CodedForce.Ground
open IU4102 IU4103 IU4103.Form IU4102.Native
universe u
variable {V : Type u} [Membership V V]

def Branches (w A K : V) : Prop :=
  fam K (el A) ∧ ∀ x k : V, val K x k → fam k (el w) ∧ ∀ n u : V, val k n u → u ∈ A

def coherentF (P G Z : Nat) : IU4102.F :=
  .all (.all (.all (.all (.all (.imp (.mem 3 (P+5))
    (.imp (coneF (P+5) (G+5) 3 2) (.imp (relF (Z+5) 4 1 3)
      (.imp (relF (Z+5) 4 0 2) (.eq 1 0)))))))))

def downF (P G Z : Nat) : IU4102.F :=
  .all (.all (.all (.all (.imp (.mem 1 (P+4))
    (.imp (coneF (P+4) (G+4) 1 0) (.imp (relF (Z+4) 3 2 1) (relF (Z+4) 3 2 0)))))))

theorem coherentS (s : Nat → V) (P G Z : Nat) :
    sat (coherentF P G Z) s ↔ Coherent (s P) (s G) (s Z) := by
  simp only [coherentF,Coherent,coneS,relS,sat,push]

theorem downS (s : Nat → V) (P G Z : Nat) :
    sat (downF P G Z) s ↔ PositiveDown (s P) (s G) (s Z) := by
  simp only [downF,PositiveDown,coneS,relS,sat,push]

variable {w a L P G T K A B i X Z : V}

theorem names_sound (H : ZF V) (oa : ord a) (lad : ladder w a L)
    (slots : ∀ i, i ∈ a → lim i → LadderDomainSet L i w)
    (fp : Frame P G) (bk : Branches w A K) (names : Names w a L P G T K A B X) :
    ∀ i Z, val X i Z → Coherent P G Z ∧ PositiveDown P G Z := by
  obtain ⟨Bad,hBad⟩ := sep H a (fun i => ∃ Z : V, val X i Z ∧
      ¬ (Coherent P G Z ∧ PositiveDown P G Z))
    (ex (both (valF 2 1 0) (.imp (both (coherentF 3 4 0) (downF 3 4 0)) .bot)))
    (push X (push P fun _ => G))
    (by intros; simp only [exS,andS,valS,coherentS,downS,sat,push])
  intro i Z iz
  apply Classical.byContradiction
  intro fail
  obtain ⟨j,jBad,min⟩ := H.2.1 Bad (fun e => e i ((hBad i).mpr
    ⟨(typed names.1 iz).1,Z,iz,fail⟩))
  obtain ⟨ja,Y,jy,no⟩ := (hBad j).mp jBad
  have prior (l W : V) (lj : l ∈ j) (lw : val X l W) :
      Coherent P G W ∧ PositiveDown P G W :=
    Classical.byContradiction (fun h =>
      min l lj ((hBad l).mpr ⟨oa.1 j ja l lj,W,lw,h⟩))
  have read := names.2 j Y jy
  apply no
  constructor
  · intro x p q d e hp pq v u
    obtain ⟨_,_,_,h⟩ := (read x d p).mp v
    obtain ⟨_,_,_,g⟩ := (read x e q).mp u
    rcases h with ⟨z,h⟩|⟨l,W,k,S,s,lw,xk,r,h⟩|⟨m,k,xk,h⟩
    · rcases g with ⟨_,g⟩|⟨l,_,_,_,s,_⟩|⟨m,_⟩
      · exact Leaf.only H h g fp pq
      · exact (z l (succMem s)).elim
      · exact (m.1 z).elim
    · rcases g with ⟨z,_⟩|⟨l',W',k',S',s',lw',xk',r',g⟩|⟨m,_⟩
      · exact (z l (succMem s)).elim
      · have el' := predEq H s' s
        subst l'
        have ew := unique names.1 lw' lw
        have ek := unique bk.1 xk' xk
        subst W' k'
        have es := ext H fun b => (r' b).trans (r b).symm
        subst S'
        exact Roster.only H h g fp (prior l W (succMem s) lw).1 pq
      · exact (m.2 ⟨l,s⟩).elim
    · rcases g with ⟨z,_⟩|⟨l,_,_,_,s,_⟩|⟨_,k',xk',g⟩
      · exact (m.1 z).elim
      · exact (m.2 ⟨l,s⟩).elim
      · have ek := unique bk.1 xk' xk
        subst k'
        exact Track.only H h g lad (slots j ja m) (bk.2 x k xk).1 (oa.1 j ja)
          names.1 hp pq (fun l W lj lw => (prior l W lj lw).1)
  · intro x d p q hp pq v
    obtain ⟨xa,bd,_,h⟩ := (read x d p).mp v
    apply (read x d q).mpr
    refine ⟨xa,bd,pq.1,?_⟩
    rcases h with ⟨z,h⟩|⟨l,W,k,S,s,lw,xk,r,h⟩|⟨m,k,xk,h⟩
    · exact Or.inl ⟨z,h.down fp pq⟩
    · exact Or.inr (Or.inl ⟨l,W,k,S,s,lw,xk,r,h.down fp pq⟩)
    · exact Or.inr (Or.inr ⟨m,k,xk,h.down lad hp pq (fun l W lj lw =>
        (prior l W lj lw).2)⟩)

end IU4101CodedForce.Ground

