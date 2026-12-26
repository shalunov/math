import ICLawEquality
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}

def lawBit (z w C g m t : V) :=
  ∃ i x p k a r u v j, op i x p ∧ G g p k ∧ cyl C i x a ∧ G m a r ∧
    numPair z w u v j ∧ numPair z w k j t ∧ G r u v
noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem bitIff (ig : inj g (tree w) (N w)) (lm : law z w (allY C) m)
    (ox : op i x p) (pk : G g p k) (ca : cyl C i x a) (ar : G m a r)
    (uv : numPair z w u v j) (kj : numPair z w k j t) :
    lawBit z w C g m t ↔ G r u v := by
  refine ⟨?_,fun gr => ⟨i,x,p,k,a,r,u,v,j,ox,pk,ca,ar,uv,kj,gr⟩⟩
  rintro ⟨i',x',p',k',a',r',u',v',j',o',pk',ca',ar',uv',kj',gr⟩
  obtain ⟨e1,e2⟩ := h.numPairUnique kj' kj
  subst k'; subst j'
  obtain ⟨e1,e2⟩ := h.numPairUnique uv' uv
  subst u'; subst v'
  rw [ig.2 _ _ _ pk' pk] at o'
  obtain ⟨e1,e2⟩ := opUnique o' ox
  subst i'; subst x'
  rw [h.cylUnique ca' ca] at ar'
  rwa [lm.1.unique ar' ar (lm.1.typed ar).1] at gr

theorem lawCoded (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w) :
    coded C (law z w (allY C)) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨g,ig⟩ := h.countableTree
  apply h.codedByBits cantor (h.namedLaws C) (lawBit z w C g) (by fm)
  intro m n lm ln same
  apply h.cylDetermine ad cantor lm ln
  intro i y a r s ni cy mr ns
  obtain ⟨x,xi,xy⟩ := h.trace y i
  have cx : cyl C i x a := fun t => (cy t).trans
    (and_congr_right' ⟨fun u => xy.trans u,fun u => xy.symm.trans u⟩)
  obtain ⟨p,ox⟩ := h.opExists i x
  obtain ⟨k,pk⟩ := ig.1.val (x := p) ⟨i,x,ni,xi,ox⟩
  apply h.cutExt (lm.1.typed mr).2 (ln.1.typed ns).2
  intro u v uv
  obtain ⟨j,qj,_⟩ := h.numPairExists uv.1 uv.2.1
  obtain ⟨t,kt,_⟩ := h.numPairExists (ig.1.typed pk).2 (numPairNat qj)
  exact (h.bitIff ig lm ox pk cx mr qj kt).symm.trans
    ((same t (numPairNat kt)).trans (h.bitIff ig ln ox pk cx ns qj kt))

theorem fitsCoded {κ : V} (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w) :
    coded C (fits z w C q κ) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨g,ig⟩ := h.lawCoded ad cantor
  obtain ⟨f,ff,pf⟩ := h.assignOn (h.namedFits C q κ) (G g) (by fm) (members C)
    (fun _ ok => ig.1.2 _ ok.1) (fun _ _ _ u => (ig.1.typed u).2)
  exact ⟨f,ff,fun _ _ _ u v => ig.2 _ _ _ ((pf _ _).mp u).2 ((pf _ _).mp v).2⟩
end ZF
end
end IU842
