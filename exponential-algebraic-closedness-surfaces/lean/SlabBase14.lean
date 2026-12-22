module
public import SlabCodimension14

@[expose] public section
noncomputable section
open Set AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative.Slab
variable {K R : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K]
variable {n : ℕ}
abbrev RowZ (n : ℕ) := Fin n → ℤ

def localSlice {T A : Type*} [CommRing T] [AddCommGroup A] (F : T[A]) (J : Finset A) : T[A] :=
  ofCoeff (F.coeff.filter (fun t => t ∈ J))

theorem localSlice_map {T U A : Type*} [CommRing T] [CommRing U] [AddCommGroup A]
    (η : T →+* U) (F : T[A]) (J : Finset A) :
    mapRingHom A η (localSlice F J) = localSlice (mapRingHom A η F) J := by
  ext a
  simp only [coeff_mapRingHom,localSlice,coeff_ofCoeff,Finsupp.filter_apply]
  by_cases h : a ∈ J <;> simp [h]

def localBad {T A : Type*} [CommRing T] [AddCommGroup A] (S : Finset A) (F E : T[A]) : T[A] :=
  E * ∏ J ∈ S.powerset.filter (fun J => J.Nonempty ∧ J ⊂ S), localSlice F J

theorem localBad_map {T U A : Type*} [CommRing T] [CommRing U] [AddCommGroup A]
    (η : T →+* U) (S : Finset A) (F E : T[A]) :
    mapRingHom A η (localBad S F E) = localBad S (mapRingHom A η F) (mapRingHom A η E) := by
  simp [localBad,localSlice_map]

theorem bad_eq_local (F E : LaurentRing K n) : badEquation F E = localBad F.coeff.support F E := by
  classical
  have e (J : Finset (RowZ n)) : keep F (fun a => a ∈ J) = localSlice F J := by
    ext a
    rw [keep_coeff]
    by_cases h : a ∈ J <;> simp [localSlice,h]
  simp only [badEquation,localBad,e]
  congr 3

/-- The *same* finite collection of bad-locus memberships is true on every
    fiber of one principal open. In particular the optional exceptional equation
    (not just the proper subsums) is specialized along with the hypersurface. -/
theorem spread_bad_family {ι : Type*} [Fintype ι] (F E : LaurentRing K n)
    (B : ι → LaurentRing K n) (hB : ∀ i, B i ∈ badIdeal F E) :
    ∃ d : R, d ≠ 0 ∧ ∃ φ : Localization.Away d →+* K, Function.Injective φ ∧
      (∀ x : R, φ (algebraMap R _ x) = algebraMap R K x) ∧
      ∃ F' E' : AddMonoidAlgebra (Localization.Away d) (RowZ n),
      ∃ B' : ι → AddMonoidAlgebra (Localization.Away d) (RowZ n),
      mapRingHom _ φ F' = F ∧ mapRingHom _ φ E' = E ∧ (∀ i, mapRingHom _ φ (B' i) = B i) ∧
      ∀ (L : Type*) [Field L] (η : Localization.Away d →+* L),
        (mapRingHom _ η F').coeff.support = F.coeff.support ∧
        (mapRingHom _ η E').coeff.support = E.coeff.support ∧
        (∀ i, (mapRingHom _ η (B' i)).coeff.support = (B i).coeff.support) ∧
        ∀ i, mapRingHom _ η (B' i) ∈ badIdeal (mapRingHom _ η F') (mapRingHom _ η E') := by
  classical
  have cert (i : ι) : ∃ (m : ℕ) (X Y : LaurentRing K n),
      X*F + Y*badEquation F E = (B i)^m := by
    obtain ⟨m,hm⟩ := Ideal.mem_radical_iff.mp (hB i)
    obtain ⟨X,Y,he⟩ := Ideal.mem_span_pair.mp hm
    exact ⟨m,X,Y,he⟩
  choose m X Y he using cert
  let ix := Bool ⊕ (ι ⊕ (ι ⊕ ι))
  let P : ix → LaurentRing K n :=
    Sum.elim (fun b => if b then F else E) (Sum.elim B (Sum.elim X Y))
  obtain ⟨d,hd,φ,hφ,hcomm,Q,hQ,hsupp⟩ := spread_laurent_family (R := R) P
  let FF := Q (.inl true)
  let EE := Q (.inl false)
  let BB i := Q (.inr (.inl i))
  let XX i := Q (.inr (.inr (.inl i)))
  let YY i := Q (.inr (.inr (.inr i)))
  have eF : mapRingHom _ φ FF = F := hQ (.inl true)
  have eE : mapRingHom _ φ EE = E := hQ (.inl false)
  have eB i : mapRingHom _ φ (BB i) = B i := hQ _
  have eX i : mapRingHom _ φ (XX i) = X i := hQ _
  have eY i : mapRingHom _ φ (YY i) = Y i := hQ _
  refine ⟨d,hd,φ,hφ,hcomm,FF,EE,BB,eF,eE,eB,?_⟩
  intro L _ η
  have sf : (mapRingHom _ η FF).coeff.support = F.coeff.support := hsupp L η (.inl true)
  refine ⟨sf,hsupp L η (.inl false),fun i => hsupp L η (.inr (.inl i)),?_⟩
  intro i
  have eq : XX i*FF + YY i*localBad F.coeff.support FF EE = (BB i)^m i := by
    apply AddMonoidAlgebra.map_injective φ.toAddMonoidHom hφ
    change mapRingHom _ φ _ = mapRingHom _ φ _
    simp only [map_add,map_mul,map_pow,localBad_map,eX,eY,eF,eE,eB,← bad_eq_local]
    exact he i
  apply Ideal.mem_radical_iff.mpr
  refine ⟨m i,Ideal.mem_span_pair.mpr ⟨mapRingHom _ η (XX i),mapRingHom _ η (YY i),?_⟩⟩
  have h := congrArg (mapRingHom _ η) eq
  simpa only [map_add,map_mul,map_pow,localBad_map,bad_eq_local,sf] using h

end EAC.ResultI.Count.HP.Path.Relative.Slab
end
