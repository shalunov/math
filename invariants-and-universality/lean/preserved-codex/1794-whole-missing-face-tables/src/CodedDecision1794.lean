import CodedCover1794

/-! Use the same hereditary array evaluation on arbitrary faithful internal site and face codes. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}
open IU1632
variable {I : Type (u+1)} {X : I → Type (u+1)} {s₀ : Spaces.{u}}
variable {l₀ : Coordinates X}
variable {A L : Obj.{u}}
def Coordinates.codedAt (l₀ : Coordinates X) (D E g K L Z : Obj.{u})  :=
  ∀ x ∈ l₀.ports, ∀ i ∈ K, pairSet x i ∈ Z →
    ∀ y ∈ K, pairSet x y ∈ L ↔ ReadIndex D E g i y

theorem Ground.descend_coded_tuple [Finite I] (d : Ground V) (hi : keys I ∈ V) (hk : K ∈ V)
    (args : ∀ t, t ∈ A ↔ SetFunction (keys I) K t)
    (f : SetFunction l₀.ports K Z)
    (code : l₀.codedAt D E g K L Z)
    (read : ∀ i ∈ K, ∀ y ∈ K, pairSet i y ∈ F ↔ ReadIndex D E g i y)
    (h : SetFunction (keys I) K r) (x : Tuple X) (a : l₀.matchesAt K L r x) :
    ∃ t ∈ A, l₀.matchesAt K Z t x ∧ PushTuple (keys I) K F t r := by
  choose i h₁ u using fun j => (f.2 _ (l₀.port.inside (tag X x j))).1
  obtain ⟨t,_,fn,m⟩ := d.graph_of_values hi hk (keys_enum _) i h₁
  refine ⟨_,(args _).mpr fn,fun j => ⟨_,h₁ j,u j,m j⟩,?_⟩
  intro z hz b hb c hc tb rc
  obtain ⟨j,ej⟩ := ((keys_enum _).all _).mp hz
  obtain ⟨_,hy,ly,ry⟩ := a j
  have h' := (keys_enum _).inside j
  have eb := (fn.2 _ h').2 _ (h₁ j) _ hb (m j)
    ((PSet.Mem.congr_left (pairSet_congr ej (.refl _))).mp tb)
  have ec := (h.2 _ h').2 _ hy _ hc ry
    ((PSet.Mem.congr_left (pairSet_congr ej (.refl _))).mp rc)
  exact (PSet.Mem.congr_left (pairSet_congr eb ec)).mp ((read _ (h₁ j) _ hy).mpr
    ((code _ (l₀.port.inside _) _ (h₁ j) (u j) _ hy).mp ly))


def Coordinates.reads (l₀ : Coordinates X) (C K J A B W Z : Obj.{u})  (t : Spaces.{u}) :=
  ∀ x : Tuple X, ∃ r ∈ t.args, l₀.matchesAt K Z r x ∧
    ∀ b ∈ t.reals, pairSet (l₀.site x) b ∈ A →
      ∀ y ∈ K, pairSet y b ∈ B → ∃ q ∈ C, tag3 (pairSet J r) y q ∈ W


theorem Producer.coded_decision [Finite I] (p : Producer V C R g e k)
    (c : Catalogue V C R K D E) (hm : M ∈ K)
    (hi : keys I ∈ V) (ht : l₀.ports ∈ V)
    (domain : FullSpaces (byNames V C g) omegaCode K (keys I) l₀.nodes l₀.ports s₀)
    (cont : RealSize (byNames V C g) omegaCode K)
    (hu : T ∈ V) (pr : Cartesian J s₀.args T)
    (hw : W ∈ byNames V C g) (array : SetFunction J s₀.rules W) :
    ∃ H ∈ byNames V C g, SetFunction K s₀.reals H ∧
    ∃ t ∈ V, ∃ f ∈ byNames V C g, SetFunction T K f ∧ Decision T K g t f k ∧
      ∀ A ∈ s₀.outputs, l₀.Row s₀ K J W A →
        ∃ i ∈ J, ∃ Z ∈ V, SetFunction l₀.ports K Z ∧
          l₀.reads C K i A H t Z s₀ := by
  have l := p.context
  have h := domain
  have hk := c.colors
  obtain ⟨ha,args⟩ := l.d.finite_space hi hk (keys_enum _) p.old p.transitive h.args h.arguments
  obtain ⟨H,hh,code,onto,inj⟩ := cont.identify p.transitive h.reals h.subsets
  obtain ⟨Y,hy,fn,rd⟩ := p.index_graph c
  obtain ⟨F,hF,push,v⟩ := p.tuple_graph hi (keys_enum _) hk ha args hy fn
  obtain ⟨f,hf,eval,r⟩ := p.evaluate_array hu pr hk h.rules h.decoderSet hw array hF push hh
    code onto inj
  obtain ⟨t,hb,dec⟩ := l.decision p.collection hu hk hm hf eval
  refine ⟨_,hh,code,_,hb,_,hf,eval,dec,?_⟩
  rintro A ha ⟨i,ij,D',hd,di,L,hl,run⟩
  have lv := p.transitive h.assignments hl
  obtain ⟨k₀,_⟩ := repr_all K hm
  obtain ⟨Z,hz,zfn,u⟩ := l.coded_function c p.collection p.dense ht (repr_enum K) k₀
    lv ((h.labelSet _ lv).mp hl)
  refine ⟨_,ij,_,hz,zfn,fun x => ?_⟩
  obtain ⟨a,at',b,bs,o,m,e'⟩ := run x
  obtain ⟨w,wa,m',p'⟩ := l.d.descend_coded_tuple hi hk args zfn u rd ((args _).mp at') x m
  refine ⟨_,wa,m',fun z zs e₁ y yk e₂ => ?_⟩
  have table := (h.tableSet _ (p.transitive h.outputs ha)).mp ha
  have eq := (table.2 _ (l₀.node.inside x)).2 _ bs _ zs o e₁
  have wt := (pr _).mpr ⟨_,ij,_,wa,.refl _⟩
  have h' := r _ ij _ wa _ yk (eval_iff.mpr ⟨_,di,_,(v _ wa _ at').mpr p',_,e₂,
    (PSet.Mem.congr_left (pairSet_congr (.refl _) eq)).mp e'⟩)
  obtain ⟨q,_,d⟩ := (dec.read _ wt _ yk).mp h'
  exact ⟨_,l.o.inside q,d⟩



end IU1794.Extension.Internal.Ordinary.Total
end
