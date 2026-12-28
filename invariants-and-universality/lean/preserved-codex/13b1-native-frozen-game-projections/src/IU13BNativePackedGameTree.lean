import IU13BNativeInputWindows

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000

open IU16410 IU16410.ZFCModel IU13B.ModelBT.Wadge
open IU13B2.Dyadic.StemCode IU13B1.Skipped

namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}} {π κ C T l r : M.obj}

def PackNode (M : ZFCModel.{0}) (n l r z u p g : M.obj) :=
  M.ordered (M.ordered (M.ordered n (M.ordered p g)) (M.ordered n (M.ordered p u)))
    (M.ordered l (M.ordered r z))

def PackedGameTree (M : ZFCModel.{0}) (π C T : M.obj) :=
  ∀ v, M.mem v T ↔ ∃ n l r z u p g, v = PackNode M n l r z u p g ∧
    M.mem n M.omega ∧ M.sub l n ∧ M.sub r n ∧ M.sub z n ∧ InputWindow M π n l r z u ∧
    M.mem (M.ordered (M.ordered n (M.ordered p g)) (M.ordered n (M.ordered p u))) C

theorem exists_packedGameTree (M : ZFCModel.{0}) (π C : M.obj) :
    ∃ T, PackedGameTree M π C T := by
  let K := M.power M.omega
  obtain ⟨D,d⟩ := M.cartesian K K
  obtain ⟨U,u⟩ := M.cartesian K D
  obtain ⟨A,a⟩ := M.cartesian C U
  obtain ⟨T,t⟩ := M.cut A
    (push π (push C (push M.omega (push M.empty (push M.one (M.env M.two))))))
    (fun e => ∃ n l r z u p g j k b c f s q, f = M.ordered p g ∧
      q = M.ordered p u ∧ j = M.ordered n f ∧ k = M.ordered n q ∧ b = M.ordered j k ∧
      s = M.ordered r z ∧ c = M.ordered l s ∧ e 0 = M.ordered b c ∧ M.mem n (e 3) ∧
      M.sub l n ∧ M.sub r n ∧ M.sub z n ∧
      RowWindow M (e 1) (e 4) n l u ∧ RowWindow M (e 1) (e 5) n r u ∧
      RowWindow M (e 1) (e 6) n z u ∧ M.mem b (e 2))
    (by unfold RowWindow Address; sets16410)
  refine ⟨T,fun v => (t v).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,n,l,r,z,u',p,g,j,k,b,c,f,s,q,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hn,ls,rs,zs,w₁,w₂,w₃,cm⟩
    exact ⟨n,l,r,z,u',p,g,rfl,hn,ls,rs,zs,⟨w₁,w₂,w₃⟩,cm⟩
  · rintro ⟨n,l,r,z,u',p,g,rfl,hn,ls,rs,zs,⟨w₁,w₂,w₃⟩,cm⟩
    have bit (x : M.obj) (h : M.sub x n) : M.mem x K :=
      (M.laws.power_spec _ _).mpr (fun i hi => M.omega_ord.1 _ hn _ (h _ hi))
    have pl := bit _ ls
    have pr := bit _ rs
    have pz := bit _ zs
    refine ⟨(a _).mpr ⟨_,_,cm,(u _).mpr ⟨l,_,pl,(d _).mpr ⟨r,z,pr,pz,rfl⟩,rfl⟩,rfl⟩,?_⟩
    exact ⟨n,l,r,z,u',p,g,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hn,ls,rs,zs,w₁,w₂,w₃,cm⟩

private theorem packedGameTree_at (h : PackedGameTree M π C T)
    (n l r z u p g : M.obj) :
    M.mem (PackNode M n l r z u p g) T ↔
      M.mem n M.omega ∧ M.sub l n ∧ M.sub r n ∧ M.sub z n ∧ InputWindow M π n l r z u ∧
      M.mem (M.ordered (M.ordered n (M.ordered p g)) (M.ordered n (M.ordered p u))) C := by
  refine (h _).trans ⟨?_,fun a => ⟨n,l,r,z,u,p,g,rfl,a⟩⟩
  rintro ⟨n',l',r',z',u',p',g',eq,pr⟩
  obtain ⟨g₁,g₂⟩ := ordered_inj (M := M) eq
  obtain ⟨s₁,s₂⟩ := ordered_inj (M := M) g₁
  obtain ⟨nl,pg⟩ := ordered_inj (M := M) s₁
  obtain ⟨_,pu⟩ := ordered_inj (M := M) s₂
  obtain ⟨pp,gg⟩ := ordered_inj (M := M) pg
  obtain ⟨_,uu⟩ := ordered_inj (M := M) pu
  obtain ⟨ll,rrz⟩ := ordered_inj (M := M) g₂
  obtain ⟨rr,zz⟩ := ordered_inj (M := M) rrz
  exact nl.symm ▸ ll.symm ▸ rr.symm ▸ zz.symm ▸ uu.symm ▸ pp.symm ▸ gg.symm ▸ pr

def PackedGameBranch (M : ZFCModel.{0}) (κ T l r : M.obj) :=
  ∃ z a x f, real M z ∧ real M a ∧ real M x ∧ M.Map f M.omega κ ∧ ∀ n, M.mem n M.omega →
    ∃ l₀ r₀ z₀ u p g, BitsAt M l n l₀ ∧ BitsAt M r n r₀ ∧ BitsAt M z n z₀ ∧
      BitsAt M a n u ∧ BitsAt M x n p ∧ M.sub g f ∧ M.mem (PackNode M n l₀ r₀ z₀ u p g) T

private theorem get_bits (M : ZFCModel.{0}) (x n : M.obj) : ∃ u, BitsAt M x n u := by
  obtain ⟨u,c⟩ := M.cut n (M.env x) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  exact ⟨u,fun i h => ((c i).mp h).1,fun i hi => (c i).trans (and_iff_right hi)⟩

theorem packedGameBranch_iff (grid : Grid M π) (t : PackedGameTree M π C T) :
    PackedGameBranch M κ T l r ↔ GameTreeProjects M π κ C l r := by
  constructor
  · rintro ⟨z,a,x,f,zr,ar,xr,fm,b⟩
    refine ⟨z,a,x,f,zr,ar,xr,?_,fm,?_⟩
    · apply inputs_of_all_windows grid
      intro n hn
      obtain ⟨l₀,r₀,z₀,u,p,g,lb,rb,zb,ab,_,_,root⟩ := b _ hn
      exact ⟨l₀,r₀,z₀,u,lb,rb,zb,ab,((packedGameTree_at t _ _ _ _ _ _ _).mp root).2.2.2.2.1⟩
    · intro n hn
      obtain ⟨l₀,r₀,z₀,u,p,g,_,_,_,ab,pb,gs,root⟩ := b _ hn
      exact ⟨u,p,g,ab,pb,gs,((packedGameTree_at t _ _ _ _ _ _ _).mp root).2.2.2.2.2⟩
  · rintro ⟨z,a,x,f,zr,ar,xr,inp,fm,b⟩
    refine ⟨z,a,x,f,zr,ar,xr,fm,?_⟩
    intro n hn
    obtain ⟨u,p,g,ab,pb,gs,root⟩ := b _ hn
    obtain ⟨l₀,lb⟩ := get_bits M l n
    obtain ⟨r₀,rb⟩ := get_bits M r n
    obtain ⟨z₀,zb⟩ := get_bits M z n
    exact ⟨l₀,r₀,z₀,u,p,g,lb,rb,zb,ab,pb,gs,
      (packedGameTree_at t _ _ _ _ _ _ _).mpr
        ⟨hn,lb.1,rb.1,zb.1,inputWindow_of_inputs grid inp hn lb rb zb ab,root⟩⟩

end IU13B1.NativeProjection
