import SharpActualEMOffTail
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom.GuardedCode
variable {V : ZFCModel.{0}} {P L n e r t u a b ρ : V.obj}

/-- A literal program together with a bounded set of roots closed under
child edges. Atomic operands may lie anywhere in the model's omega. -/
structure Program (V : ZFCModel.{0}) (P L n e r : V.obj) : Prop where
  pairs : V.Product V.omega V.omega P
  table : V.Map e V.omega (V.power P)
  rank : V.Map r V.omega V.omega
  gram : sharpCodeGrammar V V.omega (sharpLiteralMasks V) e
  dec : sharpParserRanks V (sharpChildrenTags V) e r
  bound : V.mem n V.omega
  sub : V.sub L n
  closed : ∀ t i j, V.mem i L → sharpTagAt V e t i j →
    V.mem t (sharpChildrenTags V) → V.mem j L

def Entry (t u a b h j : V.obj) := (h = t ∧ j = a) ∨ (h = u ∧ j = b)

private theorem newTable (p : Program V P L n e r)
    (tw : V.mem t V.omega) (uw : V.mem u V.omega)
    (aw : V.mem a V.omega) (bw : V.mem b V.omega) :
    ∃ e', V.Map e' V.omega (V.power P) ∧ ∀ h i j, sharpTagAt V e' h i j ↔
      (V.mem i L ∧ sharpTagAt V e h i j) ∨ (i = n ∧ Entry (V := V) t u a b h j) := by
  let row (h i j : V.obj) := (V.mem i L ∧ sharpTagAt V e h i j) ∨
    (i = n ∧ Entry (V := V) t u a b h j)
  let env := push L (push e (push n (push t (push u (push a (V.env b))))))
  obtain ⟨R,rel⟩ := V.relate V.omega (V.power P) (push V.omega env)
    (fun s => ∀ i j, V.mem i (s 2) → V.mem j (s 2) → (V.atPair (s 1) i j ↔
      (V.mem i (s 3) ∧ sharpTagAt V (s 4) (s 0) i j) ∨
      (i = s 5 ∧ Entry (V := V) (s 6) (s 7) (s 8) (s 9) (s 0) j))) (by
        unfold Entry sharpTagAt
        int16410)
  change V.Rel V.omega (V.power P) R (fun h B => ∀ i j, V.mem i V.omega → V.mem j V.omega →
    (V.atPair B i j ↔ row h i j)) at rel
  obtain ⟨e',em,read⟩ := select rel (fun h _ => by
    obtain ⟨B,br⟩ := V.relate V.omega V.omega (push h env)
      (fun s => (V.mem (s 0) (s 3) ∧ sharpTagAt V (s 4) (s 2) (s 0) (s 1)) ∨
        (s 0 = s 5 ∧ Entry (V := V) (s 6) (s 7) (s 8) (s 9) (s 2) (s 1))) (by
          unfold Entry sharpTagAt
          int16410)
    exact ⟨B,(V.laws.power_spec _ _).mpr (fun _ v => (p.pairs _).mpr (br.1 _ v)),br.2⟩)
  refine ⟨e',em,fun h i j => ?_⟩
  constructor
  · intro rd
    obtain ⟨hw,iw,jw⟩ := sharp_tag_index_range p.pairs em rd
    obtain ⟨B,hB,ij⟩ := rd
    exact (read _ hw _ _ iw jw).mp ((map_at em hB).symm ▸ ij)
  · intro val
    have bound : V.mem h V.omega ∧ V.mem i V.omega ∧ V.mem j V.omega := by
      rcases val with ⟨_,rd⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact sharp_tag_index_range p.pairs p.table rd
      · exact ⟨tw,p.bound,aw⟩
      · exact ⟨uw,p.bound,bw⟩
    exact ⟨_,(em.2 _ bound.1).2,(read _ bound.1 _ _ bound.2.1 bound.2.2).mpr val⟩

private theorem newRank (p : Program V P L n e r) (rw : V.mem ρ V.omega) :
    ∃ r', V.Map r' V.omega V.omega ∧ V.app r' n = ρ ∧
      ∀ i, V.mem i L → V.app r' i = V.app r i := by
  obtain ⟨R,rel⟩ := V.relate V.omega V.omega (push n (push ρ (V.env r)))
    (fun s => (s 0 = s 2 → s 1 = s 3) ∧ (¬ s 0 = s 2 → V.atPair (s 4) (s 0) (s 1)))
    (by int16410)
  change V.Rel V.omega V.omega R (fun i v => (i = n → v = ρ) ∧ (i ≠ n → V.atPair r i v)) at rel
  obtain ⟨r',rm,read⟩ := select rel (fun i iw => by
    by_cases eq : i = n
    · exact ⟨ρ,rw,fun _ => rfl,fun ne => (ne eq).elim⟩
    exact ⟨_,(p.rank.2 _ iw).1,fun x => (eq x).elim,fun _ => (p.rank.2 _ iw).2⟩)
  refine ⟨r',rm,(read _ p.bound).1 rfl,fun i il => ?_⟩
  have inn := p.sub _ il
  exact (map_at p.rank ((read _ (V.omega_ord.1 _ p.bound _ inn)).2
    (fun eq => IU16410.not_self V _ (eq ▸ inn)))).symm

/-- Append one literal instruction, retaining every designated old node.
Other unused slots carry the empty mask. A singleton instruction is
represented by two identical entries. -/
theorem Program.append (p : Program V P L n e r)
    (tw : V.mem t V.omega) (uw : V.mem u V.omega)
    (aw : V.mem a V.omega) (bw : V.mem b V.omega) (rw : V.mem ρ V.omega)
    (mask : V.mem (V.pair t u) (sharpLiteralMasks V)) (one : t = u → a = b)
    (left : V.mem t (sharpChildrenTags V) → V.mem a L ∧ V.mem (V.app r a) ρ)
    (right : V.mem u (sharpChildrenTags V) → V.mem b L ∧ V.mem (V.app r b) ρ) :
    ∃ e' r', Program V P (V.succ n) (V.succ n) e' r' ∧
      (∀ h i j, V.mem i L → (sharpTagAt V e h i j ↔ sharpTagAt V e' h i j)) ∧
      (∀ h j, sharpTagAt V e' h n j ↔ Entry (V := V) t u a b h j) ∧
      V.app r' n = ρ ∧ ∀ i, V.mem i L → V.app r' i = V.app r i := by
  obtain ⟨e',em,read⟩ := newTable p tw uw aw bw
  obtain ⟨r',rm,head,keep⟩ := newRank p rw
  have fresh : ¬ V.mem n L := fun h => IU16410.not_self V _ (p.sub _ h)
  have old (h i j : V.obj) (il : V.mem i L) :
      sharpTagAt V e h i j ↔ sharpTagAt V e' h i j := by
    rw [read]
    exact ⟨fun rd => .inl ⟨il,rd⟩,fun q => q.elim And.right (fun v => (fresh (v.1 ▸ il)).elim)⟩
  have new (h j : V.obj) : sharpTagAt V e' h n j ↔ Entry (V := V) t u a b h j := by
    rw [read]
    exact ⟨fun q => q.elim (fun v => (fresh v.1).elim) And.right,fun r => .inr ⟨rfl,r⟩⟩
  have child {h i j : V.obj} (rd : sharpTagAt V e' h i j) (ch : V.mem h (sharpChildrenTags V)) :
      V.mem j L ∧ V.mem (V.app r' j) (V.app r' i) := by
    rcases (read _ _ _).mp rd with ⟨il,pr⟩|⟨rfl,edge⟩
    · have jl := p.closed _ _ _ il pr ch
      obtain ⟨_,iw,jw⟩ := sharp_tag_index_range p.pairs p.table pr
      rw [keep _ jl,keep _ il]
      exact ⟨jl,p.dec _ _ _ _ _ ch pr (p.rank.2 _ iw).2 (p.rank.2 _ jw).2⟩
    · have q : V.mem j L ∧ V.mem (V.app r j) ρ := by
        rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact left ch
        · exact right ch
      rw [keep _ q.1,head]
      exact q
  refine ⟨e',r',⟨p.pairs,em,rm,⟨?_,?_⟩,?_,V.laws.infinity.1.2 _ p.bound,fun _ h => h,?_⟩,
    old,new,head,keep⟩
  · intro h i j k hw ij ik
    rcases (read _ _ _).mp ij with ⟨il,pr⟩|⟨rfl,rd⟩
    · exact p.gram.1 _ _ _ _ hw pr ((old _ _ _ il).mpr ik)
    rcases rd with ⟨ht,ja⟩|⟨hu,jb⟩ <;> rcases (new _ _).mp ik with ⟨ht',ka⟩|⟨hu',kb⟩
    · exact ja.trans ka.symm
    · exact ja.trans ((one (ht.symm.trans hu')).trans kb.symm)
    · exact jb.trans ((one (ht'.symm.trans hu)).symm.trans ka.symm)
    · exact jb.trans kb.symm
  · intro i iw
    by_cases il : V.mem i L
    · obtain ⟨m,hm,active⟩ := p.gram.2 i iw
      exact ⟨m,hm,fun h hw => (exists_congr fun j => (old h i j il).symm).trans (active _ hw)⟩
    by_cases eq : i = n
    · subst i
      refine ⟨_,mask,fun h _ => ?_⟩
      rw [V.laws.pair_spec]
      constructor
      · rintro ⟨j,rj⟩
        exact ((new _ _).mp rj).imp And.left And.left
      · rintro (ht|hu)
        · exact ⟨_,(new _ _).mpr (.inl ⟨ht,rfl⟩)⟩
        exact ⟨_,(new _ _).mpr (.inr ⟨hu,rfl⟩)⟩
    refine ⟨_,emCompiler_sharp_empty_mask V,fun h _ => ?_⟩
    constructor
    · rintro ⟨j,rj⟩
      exact (((read _ _ _).mp rj).elim (fun u => il u.1) (fun u => eq u.1)).elim
    · exact fun bad => (V.laws.empty_spec _ bad).elim
  · intro h i j v w ch rd iv jw
    rw [← map_at rm iv,← map_at rm jw]
    exact (child rd ch).2
  · intro h i j _ rd ch
    exact (V.mem_succ _ _).mpr (.inl (p.sub _ (child rd ch).1))

end IU13B2.Dyadic.InternalTree.Loom.GuardedCode
