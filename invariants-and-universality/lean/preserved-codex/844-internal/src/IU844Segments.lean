import IU844Weave
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
attribute [local instance] donorStructure
variable {z o w c b C Y q f g m x y a t d h j n i s v p D X E U F K r A T B V k ρ τ ε : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3800000


theorem DoubleRun.even_lt (hd : DoubleRun w D) (zf : ZF M) (hw : Omega w)
    (di : App D i a) (dj : App D j b) : a ∈ᵐ b ↔ i ∈ᵐ j :=
  ⟨hd.reflect zf hw di dj,hd.strict zf hw di dj⟩

theorem DoubleRun.odd_lt (hd : DoubleRun w D) (zf : ZF M) (hw : Omega w)
    (di : App D i a) (dj : App D j b) (sa : Succ a c) : c ∈ᵐ b ↔ i ∈ᵐ j := by
  have bw := hd.1.2 _ _ (hd.1.1.domain dj) dj
  refine ⟨fun h => hd.reflect zf hw di dj (zf.transitiveNat hw bw _ h _ sa.mem),fun ij => ?_⟩
  exact (zf.succBelow hw bw sa (hd.strict zf hw di dj ij)).resolve_right
    (fun e => hd.odd zf hw di sa (e.symm ▸ hd.even zf hw dj))

theorem DoubleRun.next_even (hd : DoubleRun w D) (zf : ZF M) (hw : Omega w)
    (di : App D i a) (dj : App D j b) (sb : Succ b c) (sj : Succ j n) :
    a ∈ᵐ c ↔ i ∈ᵐ n := by
  rw [sb,sj,hd.even_lt zf hw di dj]
  exact or_congr_right ⟨fun e => hd.injective zf hw _ _ _ (e ▸ di) dj,fun e =>
    hd.1.1.unique (e ▸ di) dj⟩

theorem DoubleRun.next_odd (hd : DoubleRun w D) (zf : ZF M) (hw : Omega w)
    (di : App D i a) (dj : App D j b) (sb : Succ b c) (sa : Succ a d) :
    d ∈ᵐ c ↔ i ∈ᵐ j := by
  rw [sb,hd.odd_lt zf hw di dj sa]
  exact or_iff_left (fun e => hd.odd zf hw di sa (e.symm ▸ hd.even zf hw dj))

theorem seq_sub (h : IU842.seq w n a) (p : IU842.play w x) (sub : IU842.sub a x) (i v : M) :
    App a i v ↔ i ∈ᵐ n ∧ App x i v := by
  have ma := seq_maps.mp h
  have mx := seq_maps.mp p
  refine ⟨fun e => ⟨ma.1.domain e,IU842.G.liftSub sub e⟩,?_⟩
  rintro ⟨hi,xv⟩
  obtain ⟨u,au⟩ := ma.1.total hi
  exact mx.1.unique (IU842.G.liftSub sub au) xv ▸ au

theorem Weave.segment {k₁ k₂ : M} (wp : Weave D x y p)
    (px : IU842.play w x) (py : IU842.play w y)
    (sa : IU842.seq w k₁ a) (sb : IU842.seq w k₂ b) (ax : IU842.sub a x) (by' : IU842.sub b y)
    (first : ∀ i j, App D i j → (j ∈ᵐ n ↔ i ∈ᵐ k₁))
    (second : ∀ i j l, App D i j → Succ j l → (l ∈ᵐ n ↔ i ∈ᵐ k₂))
    (mh : Maps h n w) (hp : PrefixEq h p n) : Weave D a b h := by
  intro i v
  constructor
  · intro u
    have hi := mh.1.domain u
    rcases (wp i v).1 ((hp i hi v).1 u) with ⟨j,dj,xv⟩|⟨j,l,dj,sl,yv⟩
    · exact .inl ⟨j,dj,(seq_sub sa px ax j v).2 ⟨(first _ _ dj).1 hi,xv⟩⟩
    · exact .inr ⟨j,l,dj,sl,(seq_sub sb py by' j v).2 ⟨(second _ _ _ dj sl).1 hi,yv⟩⟩
  · rintro (⟨j,dj,av⟩|⟨j,l,dj,sl,bv⟩)
    · obtain ⟨jk,xv⟩ := (seq_sub sa px ax j v).1 av
      exact (hp i ((first _ _ dj).2 jk) v).2 ((wp i v).2 (.inl ⟨j,dj,xv⟩))
    · obtain ⟨jk,yv⟩ := (seq_sub sb py by' j v).1 bv
      exact (hp i ((second _ _ _ dj sl).2 jk) v).2 ((wp i v).2 (.inr ⟨j,l,dj,sl,yv⟩))


end IU844
