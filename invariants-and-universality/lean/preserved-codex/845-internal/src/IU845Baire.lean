import IU845Cylinders
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w C F X f A Y U V : M}

def Down (w f : M) := ∀ i j B D, i ∈ₘ w → j ∈ₘ w → i ∈ₘ j →
  At f i B → At f j D → Sub D B

theorem chainDown (Z : ZF M) (hw : Omega w) (g : MapOn w X f)
    (down : ∀ i j B D, Succ i j → At f i B → At f j D → Sub D B) :
    Down w f := by
  have e : ∀ j, j ∈ₘ w → ∀ i B D, i ∈ₘ j → At f i B → At f j D → Sub D B := by
    apply Z.omegaInd hw (fun j =>
      ∀ i B D, i ∈ₘ j → At f i B → At f j D → Sub D B)
    · unfold Sub
      by_formula
    · exact fun _ hz i _ _ hi => (hz i hi).elim
    · intro k kw ih j sj i B D ij ib jd
      obtain ⟨T,kt⟩ := Graph.get g kw
      have dt := down k j T D sj kt jd
      rcases (sj i).mp ij with ik|rfl
      · exact fun x xd => ih i B T ik ib kt x (dt x xd)
      · exact Graph.uniq g kt ib ▸ dt
  exact fun i j B D _ jw => e j jw i B D

theorem chainPoint (Z : ZF M) (hw : Omega w) (hc : Power w C)
    (hx : Basics w C X) (g : MapOn w X f) (down : Down w f) :
    ∃ x, x ∈ₘ C ∧ ∀ i B, At f i B → x ∈ₘ B := by
  let P (j : M) := ∃ i B, At f i B ∧ ∀ r, r ∈ₘ B → j ∈ₘ r
  have d : D (fun v : Fin 1 → M => P (v 0)) := by
    unfold P
    by_formula
  obtain ⟨x,ex⟩ := Z.sep w P d
  have xc := (hc x).mpr (fun i h => ((ex i).mp h).1)
  have bh {i B : M} (ib : At f i B) := (hx B).mp (Graph.pair g ib).2
  have point {i B : M} (ib : At f i B) : ∃ a, a ∈ₘ B := by
    obtain ⟨_,a,_,ac,t⟩ := bh ib
    exact ⟨a,(t a).mpr ⟨ac,fun _ _ => Iff.rfl⟩⟩
  refine ⟨x,xc,?_⟩
  intro i B ib
  obtain ⟨k,a,kw,ac,t⟩ := bh ib
  refine (t x).mpr ⟨xc,?_⟩
  intro j jk
  rw [ex j]
  constructor
  · exact fun ja => ⟨(hc a).mp ac j ja,i,B,ib,
      fun r rb => (((t r).mp rb).2 j jk).mp ja⟩
  · rintro ⟨_,l,D,ld,m⟩
    have iw := (Graph.pair g ib).1
    have lw := (Graph.pair g ld).1
    have e : ∃ b, b ∈ₘ B ∧ b ∈ₘ D := by
      rcases Z.compareNat hw i iw l lw with rfl|il|li
      · obtain ⟨b,bb⟩ := point ib
        exact ⟨b,bb,Graph.uniq g ib ld ▸ bb⟩
      · obtain ⟨b,bd⟩ := point ld
        exact ⟨b,down i l B D iw lw il ib ld b bd,bd⟩
      · obtain ⟨b,bb⟩ := point ib
        exact ⟨b,bb,down l i D B lw iw li ld ib b bb⟩
    obtain ⟨b,bb,bd⟩ := e
    exact (((t b).mp bb).2 j jk).mpr (m b bd)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem refineDef (C w F : M) :
    D (fun v : Fin 3 → M => ∃ S, At F (v 0) S ∧
      FirstCylinder w C (v 1) S (v 2)) := by
  unfold FirstCylinder Avoid Cylinder Fav Before MatchBits
  by_formula

/-- Baire category for the model's own Cantor space. All chosen
cylinders, the recursion sequence and the diagonal point are internal. -/
theorem cantor_baire (Z : ZF M) (hw : Omega w) (hc : Power w C)
    (basic : Basic w C A) : ¬ SmallCategory w C A := by
  rintro ⟨F,hf,cover⟩
  obtain ⟨X,hx⟩ := Z.basicSpace w C
  obtain ⟨z,hz,zw⟩ := hw.1.1
  let R (i B T : M) := ∃ S, At F i S ∧ FirstCylinder w C B S T
  have un : ∀ i, i ∈ₘ w → ∀ B, B ∈ₘ X → ∃! T, T ∈ₘ X ∧ R i B T := by
    intro i iw B bx
    obtain ⟨S,is'⟩ := Graph.get hf iw
    obtain ⟨T,h⟩ := (Graph.pair hf is').2.first Z hw ((hx B).mp bx)
    refine ⟨T,⟨(hx T).mpr h.properties.1,S,is',h⟩,?_⟩
    rintro D ⟨_,S',is'',e⟩
    rw [Graph.uniq hf is'' is'] at e
    exact e.unique h Z hw
  obtain ⟨f,g,za,step⟩ := Z.run hw hz zw ((hx A).mpr basic) R (refineDef C w F) un
  have down : Down w f := by
    apply chainDown Z hw g
    intro i j B T s ib jt
    obtain ⟨_,_,h⟩ := step i j B T s ib jt
    exact h.properties.2.1
  obtain ⟨x,_,e⟩ := chainPoint Z hw hc hx g down
  obtain ⟨i,S,fi,xs⟩ := cover x (e z A za)
  have iw := (Graph.pair hf fi).1
  obtain ⟨j,s,jw⟩ := hw.1.2 i iw
  obtain ⟨B,ib⟩ := Graph.get g iw
  obtain ⟨T,jt⟩ := Graph.get g jw
  obtain ⟨S',fi',h⟩ := step i j B T s ib jt
  exact h.properties.2.2 x (e j T jt) (Graph.uniq hf fi fi' ▸ xs)

theorem free_not_bp (Z : ZF M) (hw : Omega w) (hc : Power w C)
    (hv : Free w V) : ¬ HasBP w C V := by
  intro bp
  obtain ⟨n,r,A,nw,rc,cyl,small⟩ := free_bp_meager_open Z hw hc hv bp
  exact cantor_baire Z hw hc (A := A) ⟨n,r,nw,rc,cyl⟩ small

/-- The contrapositive packages exactly the counterexample to regularity.
No determinacy-to-BP assumption appears in this theorem. -/
theorem incomplete_non_baire (Z : ZF M) (hw : Omega w) (hc : Power w C)
    (hu : UF Y U) (bad : ¬ Complete w Y U) :
    ∃ V, Sub V C ∧ Free w V ∧ ¬ HasBP w C V := by
  obtain ⟨V,hv⟩ := incomplete_has_free Z hw hu bad
  exact ⟨V,fun x h => (hc x).mpr (hv.1.1 x h),hv,free_not_bp Z hw hc hv⟩

end IU845
