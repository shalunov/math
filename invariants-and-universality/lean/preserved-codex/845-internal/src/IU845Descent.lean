import IU845Pullback
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w C z o Y q U τ coin H ρ K σ m : M}

theorem Borel.diff {A B D : M} (hw : Omega w) (a : Borel w C A) (b : Borel w C B)
    (Z : ZF M) (d : Diff A B D) : Borel w C D := by
  obtain ⟨X,hx⟩ := Z.hasDiff C A
  obtain ⟨T,ht⟩ := Z.hasUnion X B
  refine ⟨fun x e => a.1 x ((d x).mp e).1,?_⟩
  intro S hS allCyl
  have hsx := hS.2.2.1 A X (a.2 _ hS allCyl) hx
  have hsb := b.2 _ hS allCyl
  have hst : T ∈ₘ S := by
    by_cases h : ∃ i j, i ∈ₘ w ∧ j ∈ₘ w ∧ i ≠ j
    · obtain ⟨i,j,hi,hj,ne⟩ := h
      obtain ⟨f,hf,htf⟩ := Z.bitGraph w B X (fun k => k = i)
        (dEq (atomVar 0) (atomParam i))
      have fs : MapOn w S f := by
        refine ⟨?_,hf.2⟩
        intro p hp
        obtain ⟨k,v,kw,hv,op⟩ := hf.1 p hp
        exact ⟨k,v,kw,hv.elim (fun e => e.symm ▸ hsb) (fun e => e.symm ▸ hsx),op⟩
      apply hS.2.2.2 f T fs
      intro x
      rw [ht x]
      constructor
      · exact fun e => e.elim
          (fun u => ⟨i,X,(htf i hi X).mpr (.inl ⟨rfl,rfl⟩),u⟩)
          (fun u => ⟨j,B,(htf j hj B).mpr (.inr ⟨Ne.symm ne,rfl⟩),u⟩)
      · rintro ⟨k,v,kv,xv⟩
        exact (hf.pair kv).2.elim (fun e => .inr (e ▸ xv)) (fun e => .inl (e ▸ xv))
    · exact (h (by
        obtain ⟨i,ei,iw⟩ := hw.1.1
        obtain ⟨j,sj,jw⟩ := hw.1.2 i iw
        exact ⟨i,j,iw,jw,fun eq => ei i (eq.symm ▸ (sj i).mpr (.inr rfl))⟩)).elim
  apply hS.2.2.1 T D hst
  intro x
  rw [d x,ht x,hx x]
  exact ⟨fun e => ⟨a.1 x e.1,fun h => h.elim (fun u => u.2 e.1) e.2⟩,
    fun e => ⟨Classical.byContradiction fun n => e.2 (.inl ⟨e.1,n⟩),
      fun h => e.2 (.inr h)⟩⟩

theorem null_sub_borel (Z : ZF M) (hw : Omega w) (hz : EmptySet z)
    (law : FiniteLaw w ρ (Borel w C)) {A B v : M}
    (av : At ρ A v) (bz : At ρ B z) (ab : Sub A B) : v = z := by
  obtain ⟨D,hd⟩ := Z.hasDiff B A
  have db := Borel.diff hw (law.1.pair bz).1 (law.1.pair av).1 Z hd
  obtain ⟨d,h⟩ := law.1.get db
  have dis : Disjoint A D := fun x xa xd => ((hd x).mp xd).2 xa
  have uni : Union A D B := by
    intro x
    rw [hd x]
    exact ⟨fun xb => (Classical.em (x ∈ₘ A)).imp_right fun n => ⟨xb,n⟩,
      fun e => e.elim (ab x) And.left⟩
  rcases law.2.2.1 A D B v d z dis uni av h bz with ⟨e,_⟩|⟨_,e⟩|⟨_,_,e,_⟩
  · exact Z.emptyEq e hz
  · exact e
  · exact (e hz).elim

/-- Descend an actual null exception on representatives. No selector,
quotient Fubini or measurability assumption on the quotient is needed. -/
theorem descend_exception (Z : ZF M) (s : Scope w C coin z o Y q)
    (hu : UF Y U) (ind : Indicator z o Y U τ) (rep : Represents w C Y q ρ τ)
    (link : ∀ r t y, r ∈ₘ C → At q t y → (At K r t ↔ Err Y U H r y))
    (exc : Null w C ρ z (fun t => ¬ Null w C coin z (fun r => At K r t))) :
    ∃ G, G ∈ₘ U ∧ ∀ y, y ∈ₘ G → Null w C coin z (fun r => Err Y U H r y) := by
  obtain ⟨E,_,ez,ex⟩ := exc
  let P (y : M) := ∀ t, t ∈ₘ C → At q t y → t ∈ₘ E
  have d : D (fun v : Fin 1 → M => P (v 0)) := by
    unfold P
    by_formula
  obtain ⟨D,hd⟩ := Z.sep Y P d
  have dy : Sub D Y := fun y hy => ((hd y).mp hy).1
  obtain ⟨S,v,pre,⟨_,B,_,_,_,bs,_,bv,_⟩,dv⟩ := rep.2.2 D dy
  have be : Sub B E := by
    intro t tb
    obtain ⟨tc,y,ty,yd⟩ := (pre t).mp (bs t tb)
    exact ((hd y).mp yd).2 t tc ty
  have e := null_sub_borel Z s.1 s.2.2.2.1 rep.1 bv ez be
  obtain ⟨G,hg⟩ := Z.hasDiff Y D
  have gu := (hu.diff dy hg).mpr ((ind.atZero (s.distinct Z) dy).mp (e ▸ dv))
  refine ⟨G,gu,?_⟩
  intro y gy
  obtain ⟨yy,ny⟩ := (hg y).mp gy
  apply Classical.byContradiction
  intro bad
  apply ny
  refine (hd y).mpr ⟨yy,?_⟩
  intro t tc ty
  apply ex t tc
  rintro ⟨A,ab,az,ax⟩
  exact bad ⟨A,ab,az,fun r rc er => ax r rc ((link r t y rc ty).mpr er)⟩

/-- The only two values of a dominated sublaw are its total mass and zero. -/
theorem dominated_values (Z : ZF M) (s : Scope w C coin z o Y q) (hu : UF Y U)
    (ind : Indicator z o Y U τ) (law : FiniteLaw w σ (fun a => Sub a Y))
    (total : At σ Y m)
    (dom : ∀ A a b, Sub A Y → At σ A a → At τ A b → Sub a b)
    (A v : M) (av : At σ A v) : Bit z m (A ∈ₘ U) v := by
  have hz := s.2.2.2.1
  have zero (B b : M) (h : At σ B b) (n : ¬ B ∈ₘ U) : b = z := by
    have by' := (law.1.pair h).1
    have bz := dom B b z by' h ((ind.atZero (s.distinct Z) by').mpr n)
    exact Z.emptyEq (fun i hi => hz i (bz i hi)) hz
  by_cases h : A ∈ₘ U
  · obtain ⟨B,hb⟩ := Z.hasDiff Y A
    have ay := hu.1 A h
    obtain ⟨b,hb'⟩ := law.1.get (show Sub B Y from fun x hx => ((hb x).mp hx).1)
    have eq := zero B b hb' (fun bU => (hu.diff ay hb).mp bU h)
    have dis : Disjoint A B := fun x xa xb => ((hb x).mp xb).2 xa
    have uni : Union A B Y := by
      intro x
      rw [hb x]
      exact ⟨fun xy => (Classical.em (x ∈ₘ A)).imp_right fun n => ⟨xy,n⟩,
        fun e => e.elim (ay x) And.left⟩
    refine .inl ⟨h,?_⟩
    rcases law.2.2.1 A B Y v b m dis uni av hb' total with ⟨ev,bm⟩|⟨_,vm⟩|⟨_,nb,_⟩
    · exact (Z.emptyEq ev hz).trans (eq.symm.trans bm)
    · exact vm
    · exact (nb (eq.symm ▸ hz)).elim
  · exact .inr ⟨h,zero A v av h⟩

end IU845
