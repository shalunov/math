import IU845Omega
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w Y U A g V B P i : M}

theorem ZF.pre (Z : ZF M) (A g B : M) : ∃ P, Pre A g B P := by
  apply Z.sep A (fun x => ∃ y, At g x y ∧ y ∈ₘ B)
  change D (fun v : Fin 1 → M => ∃ y, At g (v 0) y ∧ y ∈ₘ B)
  by_formula

def Push (w U A g V : M) :=
  ∀ B, B ∈ₘ V ↔ Sub B w ∧ ∃ P, Pre A g B P ∧ P ∈ₘ U

theorem ZF.push (Z : ZF M) (w U A g : M) : ∃ V, Push w U A g V := by
  obtain ⟨p,hp⟩ := Z.power w
  have d : D (fun v : Fin 1 → M => ∃ P, Pre A g (v 0) P ∧ P ∈ₘ U) := by
    unfold Pre
    by_formula
  obtain ⟨V,hv⟩ := Z.sep p (fun B => ∃ P, Pre A g B P ∧ P ∈ₘ U) d
  exact ⟨V, fun B => (hv B).trans (and_congr_left' (hp B))⟩

theorem Push.ultra (h : Push w U A g V) (Z : ZF M) (hu : UF Y U)
    (ha : A ∈ₘ U) (hg : MapOn A w g) : UF w V := by
  have toY : Sub A Y := hu.1 _ ha
  refine ⟨fun B hb => ((h B).mp hb).1,?_,?_,?_,?_,?_⟩
  · refine (h w).mpr ⟨fun _ i => i,A,?_,ha⟩
    intro x
    refine ⟨fun hx => ⟨hx,?_⟩,And.left⟩
    obtain ⟨y,hy⟩ := Graph.get hg hx
    exact ⟨y,hy,(Graph.pair hg hy).2⟩
  · intro B hb e
    obtain ⟨_,P,hp,pu⟩ := (h B).mp hb
    apply hu.notEmpty pu
    intro x hx
    obtain ⟨_,y,_,hy⟩ := (hp x).mp hx
    exact e y hy
  · intro B D hb bd dw
    obtain ⟨_,P,hp,pu⟩ := (h B).mp hb
    obtain ⟨R,hr⟩ := Z.pre A g D
    refine (h D).mpr ⟨dw,R,hr,hu.up pu ?_ (fun i hi => toY i ((hr i).mp hi).1)⟩
    intro x hx
    obtain ⟨ax,y,xy,hy⟩ := (hp x).mp hx
    exact (hr x).mpr ⟨ax,y,xy,bd y hy⟩
  · intro B D E hb hd e
    obtain ⟨bw,P,hp,pu⟩ := (h B).mp hb
    obtain ⟨_,R,hr,ru⟩ := (h D).mp hd
    obtain ⟨T,ht⟩ := Z.hasInter P R
    refine (h E).mpr ⟨fun i hi => bw i ((e i).mp hi).1,T,?_,hu.meet pu ru ht⟩
    intro x
    rw [ht x,hp x,hr x]
    constructor
    · rintro ⟨⟨xa,y,xy,yb⟩,_,z,xz,zd⟩
      exact ⟨xa,y,xy,(e y).mpr ⟨yb,Graph.uniq hg xz xy ▸ zd⟩⟩
    · rintro ⟨xa,y,xy,ye⟩
      exact ⟨⟨xa,y,xy,((e y).mp ye).1⟩,xa,y,xy,((e y).mp ye).2⟩
  · intro B D bw hd
    constructor
    · intro dv bv
      obtain ⟨_,P,hp,pu⟩ := (h B).mp bv
      obtain ⟨_,R,hr,ru⟩ := (h D).mp dv
      apply hu.notDisjoint Z pu ru
      intro x hx hx'
      obtain ⟨_,y,xy,yb⟩ := (hp x).mp hx
      obtain ⟨_,z,xz,zd⟩ := (hr x).mp hx'
      exact ((hd z).mp zd).2 (Graph.uniq hg xy xz ▸ yb)
    · intro nb
      obtain ⟨P,hp⟩ := Z.pre A g B
      obtain ⟨R,hr⟩ := Z.hasDiff Y P
      obtain ⟨T,ht⟩ := Z.hasInter A R
      have ru := (hu.diff (fun x hx => toY x ((hp x).mp hx).1) hr).mpr
        (fun pu => nb ((h B).mpr ⟨bw,P,hp,pu⟩))
      refine (h D).mpr ⟨fun y hy => ((hd y).mp hy).1,T,?_,hu.meet ha ru ht⟩
      intro x
      rw [ht x,hr x,hp x]
      constructor
      · rintro ⟨xa,_,nn⟩
        obtain ⟨y,xy⟩ := Graph.get hg xa
        exact ⟨xa,y,xy,(hd y).mpr ⟨(Graph.pair hg xy).2,fun yb => nn ⟨xa,y,xy,yb⟩⟩⟩
      · rintro ⟨xa,y,xy,yd⟩
        refine ⟨xa,toY x xa,?_⟩
        rintro ⟨_,z,xz,zb⟩
        exact ((hd y).mp yd).2 (Graph.uniq hg xz xy ▸ zb)

def Free (w V : M) := UF w V ∧
  ∀ B, B ∈ₘ V → ∀ i, i ∈ₘ w → ¬ (∀ j, j ∈ₘ B → j = i)

/-- Incompleteness yields an actual element V of the model, a free
ultrafilter on the full internal powerset of its natural numbers. -/
theorem incomplete_has_free (Z : ZF M) (hw : Omega w) (hu : UF Y U)
    (bad : ¬ Complete w Y U) : ∃ V, Free w V := by
  obtain ⟨A,g,ha,hg,avoid⟩ := incomplete_map Z hw hu bad
  obtain ⟨V,hv⟩ := Z.push w U A g
  refine ⟨V,hv.ultra Z hu ha hg,?_⟩
  intro B hb i hi eq
  obtain ⟨_,P,hp,pu⟩ := (hv B).mp hb
  obtain ⟨D,du,dis⟩ := avoid i hi
  apply hu.notDisjoint Z pu du
  intro x hx
  obtain ⟨_,j,xj,jb⟩ := (hp x).mp hx
  exact dis x (eq j jb ▸ xj)

theorem Free.tail (hv : Free w V) (Z : ZF M) (hw : Omega w) :
    ∀ i, i ∈ₘ w → ∃ T, T ∈ₘ V ∧ Disjoint T i := by
  apply Z.omegaInd hw (fun i => ∃ T, T ∈ₘ V ∧ Disjoint T i)
  · unfold Disjoint
    by_formula
  · exact fun z hz => ⟨w,hv.1.2.1,fun x _ => hz x⟩
  · rintro k kw ⟨A,ha,dis⟩ l hl
    obtain ⟨B,hb⟩ := Z.pair k k
    obtain ⟨D,hd⟩ := Z.hasDiff w B
    obtain ⟨T,ht⟩ := Z.hasInter A D
    have eq : ∀ x, x ∈ₘ B → x = k := fun x hx => ((hb x).mp hx).elim id id
    have dv := (hv.1.diff (fun x hx => (eq x hx).symm ▸ kw) hd).mpr
      (fun bv => hv.2 B bv k kw eq)
    refine ⟨T,hv.1.meet ha dv ht,?_⟩
    intro x hx xl
    obtain ⟨xa,xd⟩ := (ht x).mp hx
    exact ((hl x).mp xl).elim (dis x xa) fun e =>
      ((hd x).mp xd).2 ((hb x).mpr (.inl e))

theorem Free.finite_change (hv : Free w V) (Z : ZF M) (hw : Omega w)
    (hi : i ∈ₘ w) (ha : Sub A w) (hb : Sub B w)
    (same : ∀ j, j ∈ₘ w → ¬ j ∈ₘ i → (j ∈ₘ A ↔ j ∈ₘ B)) :
    A ∈ₘ V ↔ B ∈ₘ V := by
  obtain ⟨T,tv,dis⟩ := hv.tail Z hw i hi
  obtain ⟨S,hs⟩ := Z.hasInter T A
  have hs' : Intersection T B S := by
    intro x
    rw [hs x]
    exact and_congr_right fun xt => same x (hv.1.1 T tv x xt) (dis x xt)
  exact ⟨fun av => hv.1.up (hv.1.meet tv av hs) (fun x hx => ((hs' x).mp hx).2) hb,
    fun bv => hv.1.up (hv.1.meet tv bv hs') (fun x hx => ((hs x).mp hx).2) ha⟩

end IU845
