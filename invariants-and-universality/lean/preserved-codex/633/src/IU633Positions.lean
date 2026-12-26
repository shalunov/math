import IU633Rank
open IU16410 IU823FO IU823FO.Machine Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {K X Y b x y J g : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

theorem reverseFull (s : M.sub X K) (e : (model M).emb g X K)
    (u : ∀ y, M.mem y K → ∃ x, M.mem x X ∧ M.mem (M.ordered x y) g) :
    (model M).full K X := by
  have h {z} (hz : M.mem z K) :
      M.mem (back M g z) X ∧ M.mem (M.ordered (back M g z) z) g := by
    obtain ⟨a,ha,w⟩ := u z hz
    rw [recover e w]; exact ⟨ha,w⟩
  obtain ⟨f,hf,v⟩ := formEmb (X:=K) (Y:=X) (backDef g (V.root M)) (fun _ t => (h t).1)
    (fun a b ha hb eq => e.1.2.1 (h ha).2 (by rw [eq]; exact (h hb).2))
  refine ⟨s,f,hf,fun z hz => ?_⟩
  obtain ⟨a,ha,w⟩ := e.1.2.2 z hz
  exact ⟨a,ha,by have r := v a ha; rw [recover e w] at r; exact r⟩

theorem ordBelow (k : (model M).ordinal K) (h : M.mem b K) :
    (model M).ordinal b := by
  refine ⟨fun x hx => ⟨(k.1 _ h).2 _ hx,(k.1 _ ((k.1 _ h).1 _ hx)).2⟩,?_⟩
  exact fun X t => k.2 X (fun y hy => (k.1 _ h).1 _ (t _ hy))

theorem subOrder (k : (model M).ordinal K) (t : M.sub X K) :
    (membership M).Ordered X :=
  ⟨fun Y s => k.2 Y (fun _ h => t _ (s _ h)),
   fun _ _ h l a => (k.1 _ (t _ h)).2 _ a _ l,(model M).asym⟩

theorem fitOrder (h : embedsOrder M X b) (t : M.mem x X) :
    (membership M).placed X b x := by
  obtain ⟨f,v⟩ := h
  exact ⟨_,(v _ t).1,f,fun z hz l => ⟨(v _ t).2 _ hz l,(v _ hz).2⟩⟩

theorem shortOf (k : (model M).ordinal K) (s : M.sub X K) (n : ¬ (model M).full K X) :
    shortSeg M K X := by
  let L := membership M
  have o := subOrder k s
  have h {x} (hx : M.mem x X) := fitOrder (identityOrder s) hx
  obtain ⟨f,ef,u⟩ := formEmb (X:=X) (Y:=K) (L.posDef (V.const X) K (V.root M))
    (fun _ t => (L.spec k (h t)).1) (fun _ _ a b => Rel.inj o k a b (h a) (h b))
  have e {x} (hx : M.mem x X) : read M f x = L.pos X K x :=
    ef.1.2.1 (read_mem (M:=M) ef.1 hx).2 (u _ hx)
  apply Classical.byContradiction
  intro z
  apply n
  apply reverseFull s ef
  intro y hy
  apply Classical.byContradiction
  intro bad
  have hole (a) (ha : M.mem a X) (_ : L.placed X K a) : L.pos X K a ≠ y :=
    fun eq => bad ⟨a,ha,by rw [← eq]; exact u _ ha⟩
  apply z
  refine ⟨y,hy,f,fun a ha => ?_⟩
  rw [e ha]
  exact ⟨(Rel.noHole o k hy hole ha).2, fun b hb l => by
    rw [e hb]; exact (Rel.descend o k hb ha l (h ha)).2⟩

theorem dichotomy {L : Rel M} (o : L.Ordered X) (k : (model M).ordinal K) :
    into M X K ∨ ∃ x, M.mem x X ∧ into M K (cutSet M X (fun z => L.r z x)) := by
  by_cases p : ∀ x, M.mem x X → L.placed X K x
  · obtain ⟨f,ef,_⟩ := formEmb (X:=X) (Y:=K) (L.posDef (V.const X) K (V.root M))
      (fun _ h => (L.spec k (p _ h)).1)
      (fun _ _ a b => Rel.inj o k a b (p _ a) (p _ b))
    exact .inl ⟨f,ef⟩
  right
  have d := (L.placedDef (V.const X) K (V.root M)).neg
  obtain ⟨Z,hz⟩ := sep X d
  have ne : ∃ x, M.mem x Z := Classical.byContradiction fun n =>
    p (fun x hx => Classical.byContradiction fun bad => n ⟨x,(hz _).mpr ⟨hx,bad⟩⟩)
  obtain ⟨a,ha,la⟩ := o.least Z (fun _ t => ((hz _).mp t).1) ne
  obtain ⟨aX,bad⟩ := (hz _).mp ha
  let T := cutSet M X (fun z => L.r z a)
  have m (z) : M.mem z T ↔ M.mem z X ∧ L.r z a :=
    cut_mem _ (L.defn (V.root _) (V.const _)) _
  have all {x} (hx : M.mem x X) (u : L.placed X K x) : M.mem x T := by
    apply (m _).mpr
    refine ⟨hx,?_⟩
    obtain ⟨z,hz',l⟩ := o.least (M.pair x a) (by
      intro v hv
      rcases (M.pair_spec _ _ _).mp hv with rfl|rfl <;> assumption)
      ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl)⟩
    rcases (M.pair_spec _ _ _).mp hz' with rfl|rfl
    · exact (l _ ((M.pair_spec _ _ _).mpr (.inr rfl))).resolve_left fun e => bad (e ▸ u)
    · rcases l _ ((M.pair_spec _ _ _).mpr (.inl rfl)) with rfl|t
      · exact (bad u).elim
      · exact (bad (Rel.descend o k aX hx t u).1).elim
  have good {z} (h : M.mem z T) : L.placed X K z := by
    obtain ⟨l,v⟩ := (m _).mp h
    apply Classical.byContradiction
    intro t
    rcases la _ ((hz _).mpr ⟨l,t⟩) with rfl|s
    · exact o.asym _ _ v v
    exact o.asym _ _ v s
  obtain ⟨f,ef,u⟩ := formEmb (X:=T) (Y:=K) (L.posDef (V.const X) K (V.root M))
    (fun _ t => (L.spec k (good t)).1)
    (fun _ _ h l => Rel.inj o k ((m _).mp h).1 ((m _).mp l).1 (good h) (good l))
  have h {y} (hy : M.mem y K) :
      M.mem (back M f y) T ∧ M.mem (M.ordered (back M f y) y) f := by
    apply Classical.byContradiction
    intro n
    have hole (x) (hx : M.mem x X) (t : L.placed X K x) : L.pos X K x ≠ y := by
      intro e
      have v := u _ (all hx t)
      rw [e] at v
      exact n (by rw [recover ef v]; exact ⟨all hx t,v⟩)
    exact bad (Rel.noHole o k hy hole aX).1
  obtain ⟨g,hg,_⟩ := formEmb (X:=K) (Y:=T) (backDef f (V.root M)) (fun _ t => (h t).1)
    (fun x y hx hy eq => ef.1.2.1 (h hx).2 (by rw [eq]; exact (h hy).2))
  exact ⟨a,aX,g,hg⟩

end IU633FO
