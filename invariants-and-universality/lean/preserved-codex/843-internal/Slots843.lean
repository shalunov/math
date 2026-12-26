import Host843
open IU842
noncomputable section
namespace IU843FO
universe u
variable {V : Type u} [S : L.Structure V] {z w D l a b i j k h p t : V}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

def Slot (z D l i j : V) := ∃ k, G D i k ∧ lag z l k j
def Half (z D l p a : V) := ∀ i v, G a i v ↔ ∃ j, Slot z D l i j ∧ G p j v
def AnswerAt (z D l t h v : V) := ∃ a, Half z D l h a ∧ G t a v

variable (Z : ZF z w)
include Z

theorem half_unique {n m : V} (fa : seq w n a) (fb : seq w m b)
    (ha : Half z D l p a) (hb : Half z D l p b) : a = b :=
  Z.antisymm (Z.relSub fa.1 (fun i v q => (hb _ _).mpr ((ha i v).mp q)))
    (Z.relSub fb.1 (fun i v q => (ha _ _).mpr ((hb i v).mp q)))

theorem half_play (d : play w D) (fp : play w p) (l : V) :
    ∃ a, play w a ∧ Half z D l p a := by
  have : Nonempty V := ⟨z⟩
  have slot (i) (ni : N w i) : ∃ j, Slot z D l i j := by
    obtain ⟨k,ik⟩ := d.val ni
    by_cases e : l = z
    · exact ⟨k,k,ik,.inl ⟨e,rfl⟩⟩
    obtain ⟨j,_,s⟩ := Z.next (d.typed ik).2
    exact ⟨j,k,ik,.inr ⟨e,s⟩⟩
  obtain ⟨a,fa,sa⟩ := Z.graph w w (fun i v => ∃ j, Slot z D l i j ∧ G p j v)
    (by unfold Slot; fm) (by
      intro i hi
      obtain ⟨j,k,ik,kj⟩ := slot i hi
      have nj := Z.lagNat (d.typed ik).2 kj
      obtain ⟨v,jv⟩ := fp.val nj
      refine ⟨v,⟨(fp.typed jv).2,j,⟨k,ik,kj⟩,jv⟩,?_⟩
      rintro u ⟨_,r,⟨s,is',sr⟩,ru⟩
      obtain rfl := d.unique is' ik hi
      obtain rfl := Z.lagUnique sr kj
      exact fp.unique ru jv nj)
  refine ⟨a,fa,fun i v => (sa i v).trans ?_⟩
  exact ⟨fun r => r.2.2,fun ⟨j,s,jv⟩ =>
    ⟨(d.typed s.choose_spec.1).1,(fp.typed jv).2,j,s,jv⟩⟩

theorem half_policy (ft : fn t (hist w) (N w)) (D l : V) :
    ∃ s, fn s (hist w) (N w) ∧
      ∀ h a v, hist w h → Half z D l h a → G t a v → G s h v := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨H,hH⟩ := Z.historySet
  let R := AnswerAt z D l t
  have un (h u v) (hu : R h u) (hv : R h v) : u = v := by
    obtain ⟨a,ha,au⟩ := hu
    obtain ⟨b,hb,bv⟩ := hv
    obtain ⟨i,_,fa⟩ := (ft.typed au).1
    obtain ⟨j,_,fb⟩ := (ft.typed bv).1
    obtain rfl := half_unique Z fa fb ha hb
    exact ft.unique au bv (ft.typed au).1
  let P := fun h v => R h v ∨ (v = z ∧ ¬ ∃ y, R h y)
  obtain ⟨s,fs,ps⟩ := Z.graph H w P (by unfold P R AnswerAt Half Slot; fm) (by
    intro h _
    by_cases ex : ∃ y, R h y
    · obtain ⟨v,hv⟩ := ex
      exact ⟨v,⟨(ft.typed hv.choose_spec.2).2,.inl hv⟩,fun u hu =>
        un h u v (hu.2.resolve_right fun b => b.2 ⟨v,hv⟩) hv⟩
    · exact ⟨z,⟨Z.zero,.inr ⟨rfl,ex⟩⟩,fun u hu =>
        (hu.2.resolve_left fun r => ex ⟨u,r⟩).1⟩)
  exact ⟨s,fs.dom (fun x => (hH x).symm),fun h a v hh ah av =>
    (ps _ _).mpr ⟨(hH h).mpr hh,(ft.typed av).2,.inl ⟨a,ah,av⟩⟩⟩

theorem joined_payoff (A D : V) (total : ∀ i, N w i → ∃ n l, Slot z D l n i)
    (unique : ∀ i j k l, Slot z D l i j → Slot z D l i k → j = k) :
    ∃ W, rel W (play w) (play w) ∧
      ∀ x y p, play w x → play w y → play w p → Half z D z p x → Half z D w p y →
        (G W x y ↔ e p A) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨B,pb⟩ := Z.seqSet
  obtain ⟨W,r,hW⟩ := Z.relSet B B (fun x y => ∃ p, e p A ∧ e p B ∧
    Half z D z p x ∧ Half z D w p y) (by unfold Half Slot; fm)
  refine ⟨W,?_,?_⟩
  · intro a aw
    obtain ⟨x,y,hx,hy,o⟩ := r a aw
    exact ⟨x,y,(pb x).mp hx,(pb y).mp hy,o⟩
  intro x y p px py pp ex ey
  refine ⟨?_,fun e => (hW _ _).mpr ⟨(pb x).mpr px,(pb y).mpr py,p,e,(pb p).mpr pp,ex,ey⟩⟩
  intro u
  obtain ⟨_,_,t,ta,tb,tx,ty⟩ := (hW _ _).mp u
  suffices e : p = t from e.symm ▸ ta
  apply Z.fnExt pp ((pb t).mp tb)
  intro i v iv
  obtain ⟨n,l,slot⟩ := total i (pp.typed iv).1
  by_cases ez : l = z
  · subst l
    obtain ⟨j,sj,jv⟩ := (tx n v).mp ((ex n v).mpr ⟨i,slot,iv⟩)
    exact unique n j i z sj slot ▸ jv
  obtain ⟨k,nk,ki⟩ := slot
  have si : Slot z D w n i := ⟨k,nk,.inr ⟨Z.wne,(ki.resolve_left fun e => ez e.1).2⟩⟩
  obtain ⟨j,sj,jv⟩ := (ty n v).mp ((ey n v).mpr ⟨i,si,iv⟩)
  exact unique n j i w sj si ▸ jv
end IU843FO
