import ExtensionSquare1636

/-! Transport function sets along internal bijections, so the
exponential uses the von Neumann ω and the actual checked Λ. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

def Commutes {U : Ultra A} (F G S T : Obj U) :=
  ∀ x y u v, Edge F x u → Edge S x y → Edge G y v → Edge T u v

theorem arrow_relation (F G D E : Obj U) :
    ∃ H, Sub H (product D E) ∧ ∀ S T, Edge H S T ↔ S ∈ D ∧ T ∈ E ∧ Commutes F G S T := by
  obtain ⟨f,rfl⟩ := onto U F
  obtain ⟨g,rfl⟩ := onto U G
  let d (s t : Name A) := ⨅ x, ⨅ y, ⨅ u, ⨅ v,
    mem (pair x u) f ⇨ (mem (pair x y) s ⇨ (mem (pair y v) g ⇨ mem (pair u v) t))
  refine relation U D E d
    (fun _ => Stable.all fun _ => Stable.all fun _ => Stable.all fun _ => Stable.all fun _ =>
      (Stable.const _).imp ((Stable.has _).imp (Stable.const _)))
    (fun _ => Stable.all fun _ => Stable.all fun _ => Stable.all fun _ => Stable.all fun _ =>
      (Stable.const _).imp ((Stable.const _).imp ((Stable.const _).imp (Stable.has _)))) ?_
  intro s t
  unfold Commutes d
  refine all_iff U (Stable.all fun _ => Stable.all fun _ => Stable.all fun _ =>
    (stable_edge' _ _).imp ((stable_edge' _ _).imp (Stable.const _))) fun x => ?_
  refine all_iff U (Stable.all fun _ => Stable.all fun _ =>
    (Stable.const _).imp ((stable_edge _ _).imp
      ((stable_edge' _ _).imp (Stable.const _)))) fun y => ?_
  refine all_iff U (Stable.all fun _ =>
    (stable_edge _ _).imp ((Stable.const _).imp
      ((Stable.const _).imp (stable_edge' _ _)))) fun u => ?_
  refine all_iff U ((Stable.const _).imp ((Stable.const _).imp
    ((stable_edge _ _).imp (stable_edge _ _)))) fun v => ?_
  rw [edge_obj,edge_obj,edge_obj,edge_obj,implies,implies,implies]

theorem arrow_equip {X Y V W D E : Obj U} (hd : FunctionSet D X Y) (he : FunctionSet E V W)
    (hx : Equip X V) (hy : Equip Y W) : Equip D E := by
  obtain ⟨F,fs,fi⟩ := hx
  obtain ⟨G,gs,gi⟩ := hy
  obtain ⟨J,j,ij⟩ := inverse U fs fi
  obtain ⟨K,k,ik⟩ := inverse U gs gi
  obtain ⟨H,hH,hh⟩ := arrow_relation U F G D E
  have ar : Arr H D E := by
    refine ⟨hH,fun S hs => ?_⟩
    have s := (hd _).mp hs
    obtain ⟨R,hr,r⟩ := compose U j s
    obtain ⟨T,ht,t⟩ := compose U hr gs.1
    have c : Commutes F G S T := fun _ _ _ _ f h g => t _ _ _ (r _ _ _ ((ij ..).mp f) h) g
    refine ⟨T,⟨(he _).mpr ht,(hh ..).mpr ⟨hs,(he _).mpr ht,c⟩⟩,fun B hb => ?_⟩
    have b := (he _).mp hb.1
    refine b.ext ht fun z hz => ?_
    obtain ⟨u,hu,v,_,rfl⟩ := (prod_iff U ..).mp (b.1 z hz)
    obtain ⟨x,hx,fx⟩ := fs.2 u hu
    obtain ⟨y,hy,sy⟩ := s.value hx
    obtain ⟨w,_,gw⟩ := gs.1.value hy
    rw [b.unique (y := v) hz (((hh ..).mp hb.2).2.2 x y u w fx sy gw)]
    exact c x y u w fx sy gw
  refine ⟨H,⟨ar,fun T ht => ?_⟩,ar,fun S hs R hr T st rt => ?_⟩
  · have t := (he _).mp ht
    obtain ⟨R,hR,r⟩ := compose U fs.1 t
    obtain ⟨S,hS,s⟩ := compose U hR k
    refine ⟨S,(hd _).mpr hS,(hh ..).mpr ⟨(hd _).mpr hS,ht,fun x y u v f h g => ?_⟩⟩
    obtain ⟨b,hb,tb⟩ := t.value (fs.1.bounds f).2
    obtain ⟨a,_,ka⟩ := k.value hb
    rw [← hS.unique h (s _ _ _ (r _ _ _ f tb) ka)] at ka
    rw [gs.1.unique g ((ik ..).mpr ka)];exact tb
  · have s := (hd _).mp hs
    have r := (hd _).mp hr
    have t := (he _).mp (ar.bounds st).2
    refine s.ext r fun z hz => ?_
    obtain ⟨x,hx,y,hy,rfl⟩ := (prod_iff U ..).mp (s.1 z hz)
    obtain ⟨u,_,f⟩ := fs.1.value hx
    obtain ⟨v,_,g⟩ := gs.1.value hy
    obtain ⟨w,hw,rw'⟩ := r.value hx
    obtain ⟨a,_,ga⟩ := gs.1.value hw
    have eq := t.unique (((hh ..).mp st).2.2 x y u v f hz g) (((hh ..).mp rt).2.2 x w u a f rw' ga)
    rw [eq] at g
    rw [gi.2 y hy w hw a g ga];exact rw'

theorem equip_symm {X Y : Obj U} (h : Equip X Y) : Equip Y X := by
  obtain ⟨F,s,i⟩ := h
  obtain ⟨G,g,e⟩ := inverse U s i
  refine ⟨G,⟨g,fun x hx => ?_⟩,g,fun _ _ _ _ _ a b => s.1.unique
    ((e ..).mpr a) ((e ..).mpr b)⟩
  obtain ⟨y,hy,h⟩ := s.1.value hx
  exact ⟨y,hy,(e ..).mp h⟩

theorem exponent (h : Arithmetic U) :
    ∃ E, FunctionSet E (omega U) (card U lam) ∧ Equip (card U lam) E := by
  obtain ⟨S,hS,hc⟩ := countable_power U h
  obtain ⟨E,hE⟩ := function_set U (omega U) (card U lam)
  obtain ⟨G,s,i,_⟩ := natural_order U
  exact ⟨E,hE,equip_trans U hc (arrow_equip U hS hE ⟨G,s,i⟩ (equip_symm U h.2.1))⟩
end IU.Model1636.Extension
