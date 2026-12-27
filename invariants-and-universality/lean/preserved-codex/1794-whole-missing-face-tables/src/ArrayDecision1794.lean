import OldLabels1794

/-! A simultaneous ground decision matrix for every row of every actual array. Each successful representation supplies an old assignment, regardless of the size of its name. -/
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
variable {I : Type (u+1)} [Nontrivial I] {X : I → Type (u+1)} {s₀ : Spaces.{u}}

theorem Producer.array_decision [Finite I] (p : Producer V C R g e k)
    (c : Catalogue V C R K D E) (hm : M ∈ K)
    (hi : keys I ∈ V) (ht : keys (TaggedFace X) ∈ V)
    (domain : FaceDomain (byNames V C g) omegaCode K X s₀)
    (cont : RealSize (byNames V C g) omegaCode K)
    (hu : T ∈ V) (pr : Cartesian J s₀.args T)
    (hw : W ∈ byNames V C g) (array : SetFunction J s₀.rules W) :
    ∃ H ∈ byNames V C g, SetFunction K s₀.reals H ∧
    ∃ t ∈ V, ∃ f ∈ byNames V C g, SetFunction T K f ∧ Decision T K g t f k ∧
      ∀ A ∈ s₀.outputs, s₀.Row X K J W A →
        ∃ i ∈ J, ∃ Z ∈ V, SetFunction (keys (TaggedFace X)) K Z ∧
          PossibleRead C K i A H t Z X s₀ := by
  have l := p.context
  have h := domain.toFullSpaces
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
  obtain ⟨w,wa,m',p'⟩ := l.d.descend_tuple hi hk args zfn u rd ((args _).mp at') x m
  refine ⟨_,wa,m',fun z zs e₁ y yk e₂ => ?_⟩
  have table := (h.tableSet _ (p.transitive h.outputs ha)).mp ha
  have eq := (table.2 _ ((keys_enum _).inside (coord X x))).2 _ bs _ zs o e₁
  have wt := (pr _).mpr ⟨_,ij,_,wa,.refl _⟩
  have h' := r _ ij _ wa _ yk (eval_iff.mpr ⟨_,di,_,(v _ wa _ at').mpr p',_,e₂,
    (PSet.Mem.congr_left (pairSet_congr (.refl _) eq)).mp e'⟩)
  obtain ⟨q,_,d⟩ := (dec.read _ wt _ yk).mp h'
  exact ⟨_,l.o.inside q,d⟩

end IU1794.Extension.Internal.Ordinary.Total
end
