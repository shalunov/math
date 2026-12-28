import SharpMarkedAddressPrefix
import SharpMarkedTapeEdges
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 34000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.Cross
variable {V : ZFCModel.{0}}

def sharpBMap (F n X : Nat) : SharpBoundedFormula :=
  (SharpBoundedFormula.allMem F (.someMem (n+1) (.someMem (X+2) (sharpBOrdered 2 1 0)))).and
    ((SharpBoundedFormula.allMem n (.someMem (X+1) (sharpBAtPair (F+2) 1 0))).and
      (.allMem n (.allMem (X+1) (.allMem (X+2)
        (.imp (sharpBAtPair (F+3) 2 1) (.imp (sharpBAtPair (F+3) 2 0) (.eq 1 0)))))))

theorem sharp_bmap_sat (s : Nat → V.obj) (F n X : Nat) :
    (sharpBMap F n X).sat V s ↔ V.Map (s F) (s n) (s X) := by
  unfold sharpBMap
  simp only [SharpBoundedFormula.sat_and,SharpBoundedFormula.sat,SharpBoundedFormula.sat_someMem,
    sharp_bordered_sat,sharp_bat_pair_sat,push]
  constructor
  · rintro ⟨edges,total,unique⟩
    let A := s n
    let B := s X
    let f := s F
    obtain ⟨G,rG⟩ := V.relate A B (V.env f) (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
    change V.Rel A B G (fun i y => V.atPair f i y) at rG
    obtain ⟨m,_⟩ := rG.map (fun i hi => by
      obtain ⟨y,yB,e⟩ := total _ hi
      exact ⟨y,yB,e,fun z zB e' => (unique _ hi _ yB _ zB e e').symm⟩)
    have eq : G = f := V.laws.ext _ _ fun z => by
      constructor
      · intro zG
        obtain ⟨i,hi,rfl⟩ := m.1 _ zG
        exact (rG.2 _ _ hi (m.2 _ hi).1).mp (m.2 _ hi).2
      · intro zf
        obtain ⟨i,hi,y,hy,rfl⟩ := edges _ zf
        exact (rG.2 _ _ hi hy).mpr zf
    change V.Map f A B
    exact eq ▸ m
  · intro m
    refine ⟨?_,?_,?_⟩
    · intro z zf
      obtain ⟨i,hi,rfl⟩ := m.1 _ zf
      exact ⟨i,hi,_,(m.2 _ hi).1,rfl⟩
    · exact fun i hi => ⟨_,(m.2 _ hi).1,(m.2 _ hi).2⟩
    · exact fun i hi x hx y hy fx fy => (map_at m fx).symm.trans (map_at m fy)

def sharpBAddressOrder (F R n X : Nat) : SharpBoundedFormula :=
  .allMem n (.allMem (n+1) (.allMem (X+2) (.allMem (X+3)
    (.imp (sharpBAtPair (F+4) 3 1) (.imp (sharpBAtPair (F+4) 2 0)
      ((SharpBoundedFormula.imp (.mem 3 2) (sharpBAtPair (R+4) 0 1)).and
        (.imp (sharpBAtPair (R+4) 0 1) (.mem 3 2))))))))

def sharpBAddressInitial (F R n X : Nat) : SharpBoundedFormula :=
  .allMem n (.allMem (X+1) (.allMem (X+2)
    (.imp (sharpBAtPair (F+3) 2 1)
      (.imp (sharpBAtPair (R+3) 1 0) (.someMem (n+3) (sharpBAtPair (F+4) 0 1))))))

def sharpBAddressPrefix (F R n X : Nat) : SharpBoundedFormula :=
  (sharpBMap F n X).and ((sharpBAddressOrder F R n X).and (sharpBAddressInitial F R n X))

theorem sharp_baddress_prefix_sat (s : Nat → V.obj) (F R n X : Nat) :
    (sharpBAddressPrefix F R n X).sat V s ↔ sharpAddressPrefix V (s X) (s R) (s n) (s F) := by
  unfold sharpBAddressPrefix sharpAddressPrefix
  simp only [SharpBoundedFormula.sat_and,sharp_bmap_sat]
  apply and_congr_right
  intro m
  unfold sharpBAddressOrder sharpBAddressInitial
  simp only [SharpBoundedFormula.sat, SharpBoundedFormula.sat_and,SharpBoundedFormula.sat_someMem,
    sharp_bat_pair_sat,push]
  apply and_congr
  · constructor
    · intro h i j x y ix jy
      obtain ⟨in',xX⟩ := pair_domain m ix
      obtain ⟨jn,yX⟩ := pair_domain m jy
      exact ⟨(h _ in' _ jn _ xX _ yX ix jy).1,(h _ in' _ jn _ xX _ yX ix jy).2⟩
    · exact fun h i _ j _ x _ y _ ix jy =>
        ⟨(h i j x y ix jy).mp,(h i j x y ix jy).mpr⟩
  · constructor
    · intro h j x y jx yX xy
      obtain ⟨jn,xX⟩ := pair_domain m jx
      exact (h _ jn _ xX _ yX jx xy).imp (fun _ h => h.2)
    · intro h j _ x _ y yX jx xy
      obtain ⟨i,iy⟩ := h j x y jx yX xy
      exact ⟨i,(pair_domain m iy).1,iy⟩

def sharpBSquarePair : SharpBoundedFormula :=
  .someMem 1 (.someMem 2 (
     (sharpBOrdered 2 1 0).and (
       .someMem 4 (.someMem 5 (.someMem 6 (.someMem 7 (
         (sharpBOrdered 5 3 2).and ((sharpBOrdered 4 1 0).and
           ((SharpBoundedFormula.mem 1 3).or ((SharpBoundedFormula.eq 3 1).and (.mem 0 2)))))))))))

theorem sharp_bsquare_pair_sat (z X α : V.obj) :
    sharpBSquarePair.sat V (push z (push X (V.env α))) ↔
      ∃ x y, V.mem x X ∧ V.mem y X ∧ z = V.ordered x y ∧
      ∃ a b i j, V.mem a α ∧ V.mem b α ∧ V.mem i α ∧ V.mem j α ∧
        x = V.ordered a b ∧ y = V.ordered i j ∧ (V.mem i a ∨ (a = i ∧ V.mem j b)) := by
  unfold sharpBSquarePair
  simp only [SharpBoundedFormula.sat_someMem,SharpBoundedFormula.sat_and,sharp_bordered_sat,
    SharpBoundedFormula.sat_or,SharpBoundedFormula.sat,push]
  constructor
  · rintro ⟨x,hx,y,hy,zxy,a,aa,b,ba,i,ia,j,ja,xa,yi,lt⟩
    exact ⟨x,y,hx,hy,zxy,a,b,i,j,aa,ba,ia,ja,xa,yi,lt⟩
  · rintro ⟨x,y,hx,hy,zxy,a,b,i,j,aa,ba,ia,ja,xa,yi,lt⟩
    exact ⟨x,hx,y,hy,zxy,a,aa,b,ba,i,ia,j,ja,xa,yi,lt⟩

theorem sharp_marked_square_order {Par α X R : V.obj} (s : ordinalSquare V α X R) :
    sharpLiteralConstructible V Par X ∧ sharpLiteralConstructible V Par R := by
  have αc := sharp_literal_constructible_all_ordinals V Par s.1
  obtain ⟨X',xc,p⟩ := sharp_marked_actual_product αc αc
  have ex : X' = X := V.laws.ext _ _ fun z => (p z).trans (s.2.1 z).symm
  have xc' := ex ▸ xc
  refine ⟨xc',?_⟩
  obtain ⟨XX,xxc,xxp⟩ := sharp_marked_actual_product xc' xc'
  let w := push X (V.env α)
  have wc (i : Nat) : sharpLiteralConstructible V Par (w i) := by
    cases i with | zero => exact xc' | succ i => exact αc
  obtain ⟨Y,yc,ry⟩ := sharp_marked_separation V Par XX xxc sharpBSquarePair.compile w (fun i _ => wc i)
  have tr := sharp_literal_constructible_transitive V Par
  have abs (z : V.obj) (zxx : V.mem z XX) :=
    (sharpBSquarePair.absolute _ tr _ (fun n => by
      cases n with | zero => exact tr _ _ xxc zxx | succ n => exact wc n)).trans
        (sharp_bsquare_pair_sat z X α)
  have eq : Y = R := V.laws.ext _ _ fun z => by
    rw [ry]
    constructor
    · rintro ⟨zxx,h⟩
      obtain ⟨x,y,hx,hy,rfl,a,b,i,j,aa,ba,ia,ja,rfl,rfl,cond⟩ := (abs _ zxx).mp h
      exact (pair_lt s aa ba ia ja).mpr cond
    · intro h
      obtain ⟨x,y,hx,hy,rfl⟩ := s.2.2.1 _ h
      have xx := (xxp _).mpr ⟨x,y,hx,hy,rfl⟩
      obtain ⟨a,b,aa,ba,rfl⟩ := (s.2.1 _).mp hx
      obtain ⟨i,j,ia,ja,rfl⟩ := (s.2.1 _).mp hy
      exact ⟨xx,(abs _ xx).mpr ⟨_,_,hx,hy,rfl,a,b,i,j,aa,ba,ia,ja,rfl,rfl,(pair_lt s aa ba ia ja).mp h⟩⟩
  exact eq ▸ yc
end IU13B2.Dyadic.InternalTree.Loom
