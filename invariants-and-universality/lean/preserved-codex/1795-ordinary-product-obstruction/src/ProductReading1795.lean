import PointStreams1795

/-! The right fold evaluates the original products. Changing a
representative cannot change a product bit for a selected test. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V : SetObj.{u}}
variable {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}} {p q : A → Prop}
variable {O K Rl : S.{u}}
variable {h a b t s i j w r : A → S.{u}} 
namespace Hosts
variable (H : Hosts V) (C : Coding V O K Rl)
  {L : List S.{u}} {host arg key seq token argSlot time value : S.{u}}

variable {e outer Z x y : S.{u}}

structure Operations (h e : S.{u}) : Prop where
  unit : ∀ u ∈ H.pool, H.one h u → u.Equiv e
  total : H.allPts h fun x => H.allPts h fun y =>
    ∃ z ∈ H.pool, H.pt h z ∧ H.mul h x y z
  closed : H.allPts h fun x => H.allPts h fun y =>
    ∀ z ∈ H.pool, H.mul h x y z → H.pt h z

theorem atSlotClose (c : Frame V m) (fn : SetFunction Z K arg) (hi : argSlot ∈ Z)
    (hk : time ∈ O) (ha : token ∈ K) (hj : key ∈ K) (hy : y ∈ H.pool)
    (p : H.atSlot C host key seq token arg argSlot time x)
    (q : H.atSlot C host key seq token arg argSlot time y) :
    H.pt host x ∧ H.pt host y ∧ H.close O K host seq x y := by
  obtain ⟨l,hl,il,t,ht,u,b,hb,w,r⟩ := p
  obtain ⟨b',hb',w',r'⟩ := (H.atSlotIff C c hi fn ha hl il ht u).mp q
  have eq := (((C.funs _ (c.down C.streamsIn ht)).mp ht).2 _ hk).2 _ hb' _ hb w' w
  obtain ⟨p',t',ht',v,d,hd,g,m⟩ := r'
  exact ⟨r.1,p',H.sameTarget C c hy hj hb r
    ⟨p',t',ht',v,d,hd,(PSet.Mem.congr_left (pairSet_congr eq (.refl _))).mp g,m⟩⟩

theorem wordClose (c : Frame V m) (fn : SetFunction Z K arg) (inside : ∀ i ∈ L, i ∈ Z)
    (g : H.Basis C host e) (o : H.Operations host e)
    (test : H.useful O K host e outer key seq)
    (hk : time ∈ O) (ha : token ∈ K) (hj : key ∈ K)
    (hx : x ∈ H.pool) (hy : y ∈ H.pool)
    (p : H.word C host key seq token arg time L x)
    (q : H.word C host key seq token arg time L y) :
    H.pt host x ∧ H.pt host y ∧ H.close O K host seq x y := by
  induction L generalizing x y with
  | nil =>
    have ex := o.unit _ hx p
    have ey := o.unit _ hy q
    refine ⟨(PSet.Mem.congr_left (pairSet_congr (.refl _) ex)).mpr g.pt,
      (PSet.Mem.congr_left (pairSet_congr (.refl _) ey)).mpr g.pt,fun i hi => ?_⟩
    obtain ⟨b,hb,h,z,hz,t,u,v⟩ := test.2.2.2.2.1 _ g.unitIn g.pt i hi
    exact ⟨b,hb,h,z,hz,t,u,(PSet.Mem.congr_left
      (pairSet_congr (pairSet_congr (.refl _) ex) (pairSet_congr (.refl _) ey))).mpr v⟩
  | cons i is ih =>
    obtain ⟨a,h₁,w,b,h₂,v,m⟩ := p
    obtain ⟨a',h₃,w',b',h₄,v',m'⟩ := q
    obtain ⟨pa,pa',ea⟩ := H.atSlotClose C c fn (inside i List.mem_cons_self) hk ha hj h₃ w w'
    obtain ⟨pb,pb',eb⟩ := ih (fun j h => inside _ (List.mem_cons_of_mem i h)) h₂ h₄ v v'
    have px := o.closed _ h₁ pa _ h₂ pb _ hx m
    have py := o.closed _ h₃ pa' _ h₄ pb' _ hy m'
    exact ⟨px,py,test.2.2.2.1 _ h₁ pa _ h₂ pb _ hx px _ h₃ pa' _ h₄ pb' _ hy py m m' ea eb⟩

theorem readProduct (c : Frame V m) (fn : SetFunction Z K arg) (inside : ∀ i ∈ L, i ∈ Z)
    (g : H.Basis C host e) (o : H.Operations host e)
    (test : H.useful O K host e outer key seq)
    (hh : host ∈ V) (hg : arg ∈ V) (hz : Z ∈ V) (ne : ∃ i, i ∈ L)
    (hk : time ∈ O) (ha : token ∈ K) (hj : key ∈ K) (hs : seq ∈ C.streams)
    (ok : H.compatibleAt C L host key seq token arg)
    (hx : x ∈ H.pool) (p : H.word C host key seq token arg time L x) :
    H.read C L host arg time ↔ H.accepts O K host key seq x := by
  rw [H.fixedTest C c fn hh hg hk hz inside ne hj hs ha ok]
  constructor
  · rintro ⟨y,hy,q,z,hz,pz,bz,t⟩
    obtain ⟨px,py,r⟩ := H.wordClose C c fn inside g o test hk ha hj hx hy p q
    have par := test.2.2.1
    have refl := test.2.2.2.2.1
    have ry := (par x hx px y hy py r x hx px).mp (refl x hx px)
    exact ⟨z,hz,pz,bz,(par z hz pz y hy py t x hx px).mpr ry⟩
  exact fun u => ⟨x,hx,p,u⟩

end Hosts

end IU1795.Ordinary
end
