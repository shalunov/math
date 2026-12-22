module
public import CharbonnelSortKit14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Cell14
open EAC.ResultI.Count.HP.Uniform Uniform.Generic14
variable {P:Family} {n k:ℕ}
def pairs (D:Set (Space (n+1))):Set (Space n×ℝ):=(unpackH n).symm ⁻¹' D
@[simp] theorem inPairs {D:Set (Space (n+1))} {x:Space n} {t:ℝ}:(x,t)∈pairs D ↔ Local.put t x∈D:=Iff.rfl

theorem positive_zero (H:SortKit P) {C:Set (Space n×ℝ)} (p:P _ (unpackH n ⁻¹' C)):
 P _ {x:Space n|(x,(0:ℝ))∈closure C}:=by
 let Z:Set (Space (n+1)):={w|w 0=0}
 have zp:P _ Z:=by apply H.alg;apply format_of;intro α U q z hq hz;exact Uniform.eq (hz 0) (Uniform.c 0)
 have e:(Fin.tail:Space (n+1)→Space n) '' (closure (unpackH n ⁻¹' C)∩Z)={x:Space n|(x,(0:ℝ))∈closure C}:=by
   rw [←(unpackH n).preimage_closure];ext x;constructor
   · rintro ⟨w,⟨hw,zero⟩,rfl⟩;change (Fin.tail w,w 0)∈closure C at hw;change w 0=0 at zero;rwa [zero] at hw
   intro hx;exact ⟨Local.put 0 x,⟨hx,rfl⟩,rfl⟩
 rw [←e];exact H.ops.image Fin.succ (H.ops.inter (H.cl p) zp)

theorem positive_rank (H:SortKit P) {D:Set (Space (n+1))} (hD:P _ D) (k:ℕ):P _ (Rows.atLeast (pairs D) k):=by
 have hp:=positive_test (d:=n) H hD id (R:=fun (_:Space n) (v:Space k)=>StrictMono v) (fun _ hv=>monoF hv)
 convert! hp using 1;ext x;constructor
 · rintro ⟨v,m,a⟩;exact ⟨v,a,m⟩
 rintro ⟨v,a,m⟩;exact ⟨v,m,a⟩

theorem positive_gap (H:SortKit P) {D:Set (Space (n+1))} (hD:P _ D):P _ (Rows.gapBad (pairs D)):=by
 apply positive_zero H (C:=Rows.gapSet (pairs D))
 let R (z:Space (n+1)) (v:Space 2):=v 0<v 1 ∧ z 0=v 1-v 0
 have hr:GoodTest R:=by intro α U z w ha hz;exact (Uniform.lt (hz 0) (hz 1)).conj (Uniform.eq (ha 0) (Uniform.sub (hz 1) (hz 0)))
 convert! positive_test H hD Fin.succ hr using 1;ext z;constructor
 · rintro ⟨a,b,ha,hb,lt,eq⟩
   refine ⟨![a,b],?_,lt,eq⟩;intro i;fin_cases i;exact ha;exact hb
 rintro ⟨v,m,lt,eq⟩;exact ⟨v 0,v 1,m 0,m 1,lt,eq⟩

theorem positive_escape (H:SortKit P) {D:Set (Space (n+1))} (hD:P _ D):P _ (Rows.escapeBad (pairs D)):=by
 apply positive_zero H (C:=Rows.escapeSet (pairs D))
 let R (z:Space (n+1)) (v:Space 1):=0<z 0 ∧ 1 < |v 0| * z 0
 have hr:GoodTest R:=by
   intro α U z w hz hw
   have p:T false U (fun a=>w a 0*z a 0):=by simpa only [T,Complex.ofReal_mul] using (hw 0).mul (hz 0)
   have ps:T false U (fun a=>(w a 0*z a 0)^2):=by simpa only [T,pow_two,Complex.ofReal_mul] using p.mul p
   apply ((Uniform.lt (Uniform.c 0) (hz 0)).conj (Uniform.lt (Uniform.c 1) ps)).congr
   intro x;apply and_congr_right;intro pos
   simpa only [one_pow,abs_one,abs_mul,abs_of_pos pos] using (sq_lt_sq (a:=(1:ℝ)) (b:=w x 0*z x 0))
 convert! positive_test H hD Fin.succ hr using 1;ext z;constructor
 · rintro ⟨pos,a,mem,hit⟩;exact ⟨fun _=>a,fun _=>mem,pos,hit⟩
 rintro ⟨v,mem,pos,hit⟩;exact ⟨pos,v 0,mem 0,hit⟩

theorem continuous_label {U:Set (Space n)} {f:Space n→Space k} (cont:ContinuousOn f U) (i:Fin k):
 ContinuousOn (fun x=>f x i) U:=(continuous_apply i).continuousOn.comp cont (mapsTo_univ ..)
theorem positive_graph (H:SortKit P) {D:Set (Space (n+1))} (hD:P _ D) {U:Set (Space n)} (pU:P _ U)
 {f:Space n→Space k} (exactness:∀x∈U,Rows.exactRow (pairs D) x (f x)) (i:Fin k):
 P _ (graph U (fun x=>f x i)):=by
 let R (z:Space (n+1)) (v:Space k):=StrictMono v ∧ v i=z 0
 have hr:GoodTest R:=fun hz hw=>(monoF hw).conj (Uniform.eq (hw i) (hz 0))
 have eq:graph U (fun x=>f x i)=cyl U ∩ tupleTest D Fin.succ R:=by
   ext w;constructor
   · rintro ⟨x,hx,rfl⟩;have q:=Rows.row_of_exact (exactness x hx);exact ⟨hx,f x,q.2,q.1,rfl⟩
   rintro ⟨ux,v,m,sm,eq⟩
   have vfx:=Rows.only_row (exactness _ ux) (w:=v) ⟨sm,m⟩
   refine ⟨Fin.tail w,ux,?_⟩;rw [vfx] at eq;change Local.put (f (Fin.tail w) i) (Fin.tail w)=w;rw [eq];exact Uniform.ManyCapture14.put_tail w
 rw [eq];exact H.ops.inter (pos_cyl H.ops pU) (positive_test H hD Fin.succ hr)

theorem positive_band (H:SortKit P) {D:Set (Space (n+1))} (hD:P _ D) {U:Set (Space n)} (pU:P _ U)
 {f:Space n→Space k} (exactness:∀x∈U,Rows.exactRow (pairs D) x (f x)) (L:Finset (Fin k)):
 P _ (unpackH n ⁻¹' Rows.band U f L):=by
 let R (z:Space (n+1)) (v:Space k):=StrictMono v ∧ Rows.gap L v (z 0)
 have hr:GoodTest R:=by
   intro α U z w hz hw;apply (monoF hw).conj
   exact Form.all _ fun i=>(Uniform.imp (constF (i∈L)) (Uniform.lt (hw i) (hz 0))).conj
       (Uniform.imp (constF (i∉L)) (Uniform.lt (hz 0) (hw i)))
 have eq:unpackH n ⁻¹' Rows.band U f L=cyl U ∩ tupleTest D Fin.succ R:=by
   ext z;constructor
   · rintro ⟨h,g⟩;have e:=Rows.row_of_exact (exactness _ h);exact ⟨h,f _,e.2,e.1,g⟩
   rintro ⟨h,v,m,sm,g⟩
   have eq:=Rows.only_row (exactness _ h) (w:=v) ⟨sm,m⟩
   exact ⟨h,eq ▸ g⟩
 rw [eq];exact H.ops.inter (pos_cyl H.ops pU) (positive_test H hD Fin.succ hr)
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Cell14
end
