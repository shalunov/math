import IU1712Scale
import IU1772WitnessedProduct
/-! Specialize the witnessed extension producer twice under one choice
of T, E and O. Also recover the complete order description independently
of the countability requirement for filter existence. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace IU1712.Pairing
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
open MixedBV.Ground.Relative.Native Signed Fusion Uniform Indices
variable {M D L V a J T E X Y O S J' : ZFSet.{u}}

theorem witnessed_pair (B : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M)
    (z : Collect.CollectionZF M) (ac : Indexing M)
    (t : Target M a L) (h : Hyp M D L) (b : V ∈ M) (scale : Scale M D L V)
    [Countable ↥M] : Witnesses B h b a := by
  obtain ⟨T,E,O,o,u⟩ := Witnessed.uni_val_mixed_extension B down h z ac b scale
  have em := empty_mem (spaceFrom B down h.index) h.index
  obtain ⟨J₀,l,P,safe,dense,G,g⟩ := u ∅ em (fun _ k => (notMem_empty _ k).elim)
  obtain ⟨J₁,r,Q,safe',dense',H,k⟩ := u D h.index (fun _ p => p)
  have h₀ : Realized B h b l O P G := g
  have h₁ : Realized B h b r O Q H := k
  exact ⟨T,E,O,o,J₀,J₁,l,r,P,Q,⟨safe,dense⟩,⟨safe',dense'⟩,G,H,
    result z ac t (delta_infinite h scale) h₀ h₁⟩

/-- Extract the required part of the prescribed all-filter theorem.
Properness is witnessed by an actual new subset at every labelled site. -/
theorem realize {P : InternalForcing M} {G : Set P.Conditions} (B : GroundZF M)
    (h : Hyp M D L) (b : V ∈ M) (d : Data M D L V T E J X Y)
    (j : Table M D L V S T E J') (g : Generic P G)
    (q : let N := extension P G
         Preserves M N ∧ ¬ Forbidden B P G ∧ Scale N D L V ∧ Table N D L V S T E J' ∧
         Cof N L D ∧ Indexing N ∧ Collect.CollectionZF N ∧ M ⊆ N ∧ Space N ∧ GroundBase N ∧ O ∈ N ∧
         (∀ x, OrdinalSet x → (x ∈ N ↔ x ∈ M)) ∧ Singular N L ∧ Display N D V J' ∧
         (∃ p ∈ G, AtCondition B h.index b j.selected.1 P p) ∧
         (∀ r ∈ N, Singular N r → SingularPart N J' r {∅}) ∧
         (∀ r ∈ N, Relative.Infinite N r → InfinitePart N D V J' r {∅}) ∧
         (∀ i ∈ D, ∀ n t e, Labels L V T E i n t e → Next N t e ∧ PowerSize N n e)) :
    Realized B h b j O P G := by
  obtain ⟨pr,bad,s,tab,cf,ia,co,inc,W,base,om,ord,sg,ds,hit,si,inf,sites⟩ := q
  have fresh (i) (hi : i ∈ D) (n t e) (l : Labels L V T E i n t e) :=
    Witnessed.new_subset d h inc W hi l (sites _ hi _ _ _ l).1 (sites _ hi _ _ _ l).2
  obtain ⟨i,hi,_⟩ := d.scale.1.2.2 D (delta_lt h)
  obtain ⟨n,t,e,l⟩ := d.labels hi
  obtain ⟨x,xm,_,out⟩ := fresh i hi n t e l
  exact ⟨g,inc,⟨x,xm,out⟩,fresh,W,base,ia,co,om,ord,pr,bad,sg,cf,s,tab,ds,hit,inf,si⟩

theorem orders_and_filters (B : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M)
    (z : Collect.CollectionZF M) (ac : Indexing M)
    (t : Target M a L) (h : Hyp M D L) (b : V ∈ M) (scale : Scale M D L V) :
    Products B h b a := by
  obtain ⟨T,E,J,X,Y,d,O,om,o,ol,A,am,lang,Ξ,sr,ix,u⟩ :=
    Prescribed.uni_val_mixed B down h z ac b scale
  have em := empty_mem d.space h.index
  obtain ⟨J₀,l,F,fm,f,p,top,_,_,safe,go⟩ := u ∅ em (fun _ k => (notMem_empty _ k).elim)
  obtain ⟨J₁,r,F',fm',f',q,top',_,_,safe',go'⟩ := u D h.index (fun _ k => k)
  have left (G) (g : Generic p.forcing G) : Realized B h b l O p.forcing G := by
    obtain ⟨pr,bad,s,tab,cf,_,_,ia,co,inc,W,base,m,ord,sg,ds,hit,si,inf,sites,_⟩ := go G g
    exact realize B h b d l g ⟨pr,bad,s,tab,cf,ia,co,inc,W,base,m,ord,sg,ds,hit,si,
      fun _ k v => (inf _ k v).1,fun _ k _ _ _ lab =>
        ⟨(sites _ k _ _ _ lab).2.1,(sites _ k _ _ _ lab).2.2.1⟩⟩
  have right (G) (g : Generic q.forcing G) : Realized B h b r O q.forcing G := by
    obtain ⟨pr,bad,s,tab,cf,_,_,ia,co,inc,W,base,m,ord,sg,ds,hit,si,inf,sites,_⟩ := go' G g
    exact realize B h b d r g ⟨pr,bad,s,tab,cf,ia,co,inc,W,base,m,ord,sg,ds,hit,si,
      fun _ k v => (inf _ k v).1,fun _ k _ _ _ lab =>
        ⟨(sites _ k _ _ _ lab).2.1,(sites _ k _ _ _ lab).2.2.1⟩⟩
  have pairwise (G) (g : Generic p.forcing G) (H) (k : Generic q.forcing H) :=
    result z ac t (delta_infinite h scale) (left G g) (right H k)
  refine ⟨T,E,J,X,Y,d,O,om,o,ol,A,am,lang,Ξ,sr,ix,J₀,J₁,l,r,p.forcing,q.forcing,
    identify d om o sr ix fm f p top,identify d om o sr ix fm' f' q top',pairwise,?_⟩
  intro countable
  obtain ⟨ok,den,atP⟩ := safe countable
  obtain ⟨ok',den',atQ⟩ := safe' countable
  refine ⟨⟨ok,den⟩,⟨ok',den'⟩,?_⟩
  intro x y
  obtain ⟨G,g,xg⟩ := atP x
  obtain ⟨H,k,yh⟩ := atQ y
  exact ⟨G,H,xg,yh,pairwise G g H k⟩

end IU1712.Pairing
end
