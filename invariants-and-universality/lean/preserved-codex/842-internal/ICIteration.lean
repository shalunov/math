import ICIncrease
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}

def advance (T i m n : V) := ∃ p, op m n p ∧ G T i p
def closedUnder (w T D : V) :=
  ∀ i j m n, N w i → succ i j → G D i m → advance T i m n → G D j n
def iterateAt (z w T a i m : V) :=
  ∀ D, G D z a → closedUnder w T D → G D i m
variable {T F D : V}
noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem iteration (base : e a F)
    (total : ∀ i m, N w i → e m F → ∃! n, advance T i m n)
    (rng : ∀ i m n, advance T i m n → e n F) :
    ∃ g, fn g (N w) (members F) ∧ G g z a ∧
      ∀ i j m n, succ i j → G g i m → G g j n → advance T i m n := by
  have : Nonempty V := ⟨z⟩
  let I := iterateAt z w T a
  have step {i j m n : V} (ni : N w i) (ij : succ i j) (im : I i m)
      (mn : advance T i m n) : I j n :=
    fun D d c => c _ _ _ _ ni ij (im _ d c) mn
  have baseI : I z a := fun _ t _ => t
  obtain ⟨R,_,pr⟩ := h.relSet w F (fun i n => i = z ∧ n = a ∨
    ∃ j m, succ j i ∧ N w j ∧ I j m ∧ advance T j m n) (by fm)
  have subI {i n : V} (u : G R i n) : I i n := by
    rcases ((pr _ _).mp u).2.2 with ⟨rfl,rfl⟩|⟨j,m,ji,nj,jm,mn⟩
    · exact baseI
    · exact step nj ji jm mn
  have cover {i n : V} (u : I i n) : G R i n := by
    apply u R ((pr _ _).mpr ⟨h.zero,base,.inl ⟨rfl,rfl⟩⟩)
    intro j k m r nj jk jm mr
    exact (pr _ _).mpr ⟨h.nextMem nj jk,rng _ _ _ mr,.inr ⟨j,m,jk,nj,subI jm,mr⟩⟩
  have uniq := h.induct (fun i => ∃! n, I i n) (by fm) (by
    refine ⟨_,baseI,?_⟩
    intro n zn
    rcases ((pr _ _).mp (cover zn)).2.2 with ⟨_,rfl⟩|⟨j,_,jz,_⟩
    · rfl
    · exact (h.empty j ((jz j).mpr (.inr rfl))).elim) (by
    rintro i j ni ij ⟨m,im,un⟩
    obtain ⟨n,mn,u⟩ := total i m ni ((pr _ _).mp (cover im)).2.1
    refine ⟨n,step ni ij im mn,?_⟩
    intro r jr
    rcases ((pr _ _).mp (cover jr)).2.2 with ⟨rfl,_⟩|⟨k,s,kj,nk,ks,sr⟩
    · exact (h.empty i ((ij i).mpr (.inr rfl))).elim
    · have ki : k = i := by
        rcases h.tri nk ni with ki|ki|ik
        · rcases (kj _).mp ((ij i).mpr (.inr rfl)) with ik|e
          · exact (h.irreflexive _ (h.transNat ni _ ki _ ik)).elim
          · exact e.symm
        · exact ki
        · rcases (ij _).mp ((kj k).mpr (.inr rfl)) with ki|e
          · exact (h.irreflexive _ (h.transNat nk _ ik _ ki)).elim
          · exact e
      subst k
      rw [un s ks] at sr
      exact u _ sr)
  obtain ⟨g,fg,pg⟩ := h.assign w I (by fm) (members F) uniq
    (fun _ _ _ u => ((pr _ _).mp (cover u)).2.1)
  refine ⟨g,fg,(pg _ _).mpr ⟨h.zero,baseI⟩,?_⟩
  intro i j m n ij im jn
  obtain ⟨ni,v⟩ := (pg _ _).mp im
  obtain ⟨t,mt,_⟩ := total _ _ ni (fg.typed im).2
  have jt := (pg _ _).mpr ⟨h.nextMem ni ij,step ni ij v mt⟩
  exact fg.unique jt jn (fg.typed jn).1 ▸ mt

theorem runSteps (base : e a F) (P : V → V → Prop) (d : D₂ P)
    (total : ∀ i m, N w i → e m F → ∃! n, e n F ∧ ∃ p, op m n p ∧ P i p) :
    ∃ g, fn g (N w) (members F) ∧ G g z a ∧
      ∀ i j m n, succ i j → G g i m → G g j n → ∃ p, op m n p ∧ P i p := by
  obtain ⟨B,pB⟩ := h.product F F
  obtain ⟨T,_,pT⟩ := h.relSet w B P d
  have iff' (i m n : V) : advance T i m n ↔
      N w i ∧ e m F ∧ e n F ∧ ∃ p, op m n p ∧ P i p := by
    constructor
    · rintro ⟨p,o,t⟩
      obtain ⟨ni,pb,u⟩ := (pT _ _).mp t
      obtain ⟨x,y,xf,yf,o'⟩ := (pB p).mp pb
      exact ⟨ni,(opUnique o' o).1 ▸ xf,(opUnique o' o).2 ▸ yf,p,o,u⟩
    · rintro ⟨ni,mf,nf,p,o,u⟩
      exact ⟨p,o,(pT _ _).mpr ⟨ni,(pB _).mpr ⟨m,n,mf,nf,o⟩,u⟩⟩
  obtain ⟨g,fg,ga,pg⟩ := h.iteration (T := T) base (by
    intro i m ni mf
    obtain ⟨n,t,u⟩ := total _ _ ni mf
    exact ⟨n,(iff' _ _ _).mpr ⟨ni,mf,t⟩,fun r v => u _ ((iff' _ _ _).mp v).2.2⟩)
    (fun _ _ _ v => ((iff' _ _ _).mp v).2.2.1)
  exact ⟨g,fg,ga,fun _ _ _ _ ij im jn => ((iff' _ _ _).mp (pg _ _ _ _ ij im jn)).2.2.2⟩
end ZF
end
end IU842
