import IU892UnaryLottery
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

open IU.SmallTests.Grouped IU.SmallTests.Paste
open IU821FO (pow pow_pos)
variable {J A W P K h : X} (ad : AD w)
variable {Q X' L Y D' : X}

theorem constant_map (Z : ZF X) (a : X) (y : x ∈ₘ b) : ∃ f, MapTo f a b := by
  obtain ⟨f,h,_⟩ := Z.makeMap a b (fun v => v sndV = v (par x)) (by apply D.eq)
    (fun _ _ => ⟨x,⟨y,rfl⟩,fun _ h => h.2⟩)
  exact ⟨f,h⟩

include Z hw hc in
theorem input_nonempty (hH : PowerOf H n c) (hu : MapTo z H c) : ¬ EmptySet z := by
  obtain ⟨b,h,l⟩ := hc
  obtain ⟨a,e⟩ := constant_map Z w ((binary_cases Z hw h _).mpr (.inl rfl))
  obtain ⟨x,v⟩ := constant_map Z n ((l a).mpr e)
  obtain ⟨y,p,_,g⟩ := hu.total ((hH x).mpr v)
  exact fun t => t p g

include Z hw hc hm ad in
theorem color_lottery (hp : Prefix P n c w) (hH : PowerOf H n c) (hd : ProductOf D' H c)
    (ht : MapTo t D' c) (thin : ManyThin P n t c w)
    (hu : MapTo z H c) (avoid : Avoids P n z c w) :
    ∃ A, BankAt A w ∧ Ready A P n H z t c w ∧ ∀ i : N B, ∀ k L a E,
      ListAt A i.v k L → Get L a E → BorelRelation E c w ∧
        ∀ r v, r ∈ₘ c → Section v E r c → Budget mu v (pow (S i)).v := by
  obtain ⟨Q,hQ,ev⟩ := schedule Z hw
  obtain ⟨atoms,rest,_,cnt,bm,dr,br,nt⟩ := point_masses Z hw hc hm
  obtain ⟨R,l,u⟩ := avoid atoms bm.1 cnt
  obtain ⟨G,m,o⟩ := thin
  obtain ⟨Y,y,r⟩ := large_both Z hw hc ad hp m l
  obtain ⟨A,hA,plans⟩ := color_bank Z hw ad hc hm br nt hQ
  have nz := input_nonempty Z hw hc hH hu
  refine ⟨A,hA,⟨Y,y,?_⟩,?_⟩
  · intro x xh xg s U ws cu i iw p q rat lt
    obtain ⟨xG,xR⟩ := r x ((hH _).mp xh) xg
    obtain ⟨v,gx,na⟩ := (u x ((hH _).mp xh)).mp xR
    have vr := (dr v).mpr ⟨hu.range gx,na⟩
    obtain ⟨d,gd⟩ := hQ.total iw
    obtain ⟨b,l,V,j,pal⟩ := fix_depth Z hw hc hm br nt (hQ.range gd)
    obtain ⟨_,hb,lw,_,_,hV⟩ := id pal
    obtain ⟨b',h',p'⟩ := id hc
    have cb : PowerOf c w b := BaireCat.same_binary Z h' hb ▸ p'
    obtain ⟨a,⟨av,sa⟩,_⟩ := palette_unique Z hw cb lw hV (hu.range gx)
    obtain ⟨k,kw,_,card⟩ := palette_finite Z hw hb lw hV
    let h : N B := ⟨k,kw⟩
    let p' : N B := ⟨p,rat.1⟩
    let q' : N B := ⟨q,rat.2.1⟩
    obtain ⟨m,mw,g⟩ := Growth.usable_growth Z hw ad hc hd ht xh
      ((o x ((hH _).mp xh)).mp xG) ws cu (need h q').ok
    refine ⟨m,mw,?_⟩
    intro k kw mk L L' e read
    obtain ⟨T,hT⟩ := Z.maps k b
    exact color_fraction Z hw hc ad (p:=p') (q:=q') (r:=h) lt ht hu nz gx vr kw hb hT card av sa
      (plan_at_palette Z hw pal hT (plans i k d L gd e)) read (g k kw mk b T hb hT)
  intro i k L a E y h
  obtain ⟨_,_,_,_,_,⟨sj,_⟩,_,_,_,_,_,_,_,v,g,_,_,r⟩ := plans _ _ _ _ (ev i) y
  obtain ⟨p,u⟩ := g.total (v.domain h)
  have e := r _ _ _ u h
  exact ⟨e.1,fun r s rc sec => fee Z hw hm (pow_pos _) sj (e.2.2 r s rc sec).1⟩

#check color_lottery
#print axioms color_lottery
end IU892Transfer
